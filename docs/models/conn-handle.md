# Connection handle model

[`libp2p_conn_handle`](../reference/connections.md#function-libp2p_conn_handle)
takes explicit State, input and output pointers. Its input word names an
existing connection by its byte offset from State. The output word contains
the generation in the upper 32 bits and the slot index in the lower 32 bits.
The return status is zero.

The [reference](../../lean/Reference/ConnHandle.lean) follows the State,
Connection and Handle requirements at
`07e90c48e6417fbc449b44eb806d6b3550c12f6a`. Initialization provides a
mapped State extent and an aligned connection table with stride 1,680 and at
most 65,536 records. The caller selects a record within that table and
supplies separate aligned input and output words. The
[composition lemma](../../lean/Proofs/ConnHandleReference.lean) shows that
the previously checked Handle reference computes the connection reference
for every permitted index and generation.

The wrapper reads the relative offset from its input and the connection
table's start from State byte offset 1,296. It places those values and the
connection scale in the three words of a private stack descriptor, then
calls `libp2p_handle` with the original State and output pointers. The
x86-64 frame also reserves the outbound call area. ARM64 saves its frame
pointer and return link. RISC-V saves the return link. The wrapper restores
the frame and returns the leaf's status.

The five original callers each reserve two aligned local words. One passes
the connection's relative offset and the other receives the handle before
the caller copies it into its existing action or QUIC event field. This
also keeps the leaf's output separate from State when the QUIC event itself
lives in State.

The [linked checker](../../verification/conn-handle/check-linked.py) uses a
[Lean image export](../../verification/conn-handle/ExportImage.lean) and
checks both exact function images, the signed placement-dependent call
encoding and its resolved destination. It checks the incoming caller
frames, arguments and result stores. The ISA models cover ARM64
[decode and fetch](../../lean/Models/ConnHandleARM64.lean), x86-64
[scoped decode](../../lean/Models/ConnHandleX86_64.lean) and RISC-V
[mixed-width instruction sites](../../lean/Models/ConnHandleRISCV64.lean).
The [Linux vectors](../../tests/runner/conn-handle.c) include the first and
last permitted slot, the full generation range, return status and buffer
guards.
