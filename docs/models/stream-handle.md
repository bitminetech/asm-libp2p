# Stream handle model

[`libp2p_stream_handle`](../reference/streams.md#function-libp2p_stream_handle)
takes explicit State, input and output pointers. Its input word names an
existing stream by its byte offset from State. The output word contains
the generation in the upper 32 bits and the slot index in the lower 32 bits.
The return status is zero.

The [reference](../../lean/Reference/StreamHandle.lean) follows the State,
Stream and Handle requirements at
`ee3fd2dbf0de421ec29621f2f8158feae28a64dc`. Initialization provides a
mapped State extent and an aligned stream table with stride 368 and at
most 1,048,576 records. The caller selects a record within that table and
supplies separate aligned input and output words. The
[composition lemma](../../lean/Proofs/StreamHandleReference.lean) shows that
the previously checked Handle reference computes the stream reference
for every permitted index and generation.

The wrapper reads the relative offset from its input and the stream
table's start from State byte offset 1,312. It places those values and the
stream scale in the three words of a private stack descriptor, then
calls `libp2p_handle` with the original State and output pointers. The
x86-64 frame also reserves the outbound call area. ARM64 saves its frame
pointer and return link. RISC-V saves the return link. The wrapper restores
the frame and returns the leaf's status.

The seven original calls use aligned local input and output words before
copying the result into the existing action or QUIC event. Stream data uses
two idle Copy workspace words before that workspace is initialized. Stream
negotiation uses extra slots after its existing Handle descriptor and result.
The QUIC caller uses a local output before storing into State.

The [linked checker](../../verification/stream-handle/check-linked.py) uses a
[Lean image export](../../verification/stream-handle/ExportImage.lean) and
checks both exact function images, the signed placement-dependent call
encoding and its resolved destination. It checks the incoming caller
frames, arguments and result stores. The ISA models cover ARM64
[decode and fetch](../../lean/Models/StreamHandleARM64.lean), x86-64
[scoped decode](../../lean/Models/StreamHandleX86_64.lean) and RISC-V
[mixed-width instruction sites](../../lean/Models/StreamHandleRISCV64.lean).
The [Linux vectors](../../tests/runner/stream-handle.c) include the first and
last permitted slot, the full generation range, return status and buffer
guards.

The placement-parametric equal theorems cover the exact return word and
status, first return, register and memory frames, public trace, architectural
timing and effects, and finite disjoint peer schedules. In RISC-V the
scheduler replays each fetched wrapper instruction and each instruction of
the verified Handle leaf under finite peer writes outside the protected
executable, State, descriptor, input and output extents. The boundary
requires ordinary mapped memory and stable access grants for those extents.
The 30 retired instructions include both the wrapper and leaf. The timing
claim concerns the architectural profile and instruction trace.

The workflow checks the theorem types against a separately pinned closure of
the reference, models and requirements. That closure imports no StreamHandle
proof providers. It checks permitted axioms and replays the equal, serial
and schedule proofs in a fresh kernel, then binds each target receipt to the
checked executable's SHA-256 and its ordinary scenario run.
