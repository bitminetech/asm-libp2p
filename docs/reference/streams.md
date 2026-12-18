# Streams

Streams: open, read, write and close.

## Contents

### Functions

- [`libp2p_stream_index`](#function-libp2p_stream_index): gives the index of a stream slot.
- [`libp2p_stream_at`](#function-libp2p_stream_at): gives the stream slot of an index.
- [`libp2p_stream_conn`](#function-libp2p_stream_conn): gives the connection of a stream.
- [`libp2p_stream_handle`](#function-libp2p_stream_handle): gives the handle of a stream.
- [`libp2p_stream_new`](#function-libp2p_stream_new): takes a stream slot.
- [`libp2p_stream_free`](#function-libp2p_stream_free): frees a stream slot.
- [`libp2p_stream_kill`](#function-libp2p_stream_kill): ends a stream at once.
- [`libp2p_stream_failed`](#function-libp2p_stream_failed): gives STREAM_FAILED.
- [`libp2p_stream_queue`](#function-libp2p_stream_queue): queues bytes on a stream.
- [`libp2p_stream_ms_out`](#function-libp2p_stream_ms_out): queues a multistream message on a stream.
- [`libp2p_stream_ms_proto`](#function-libp2p_stream_ms_proto): queues the message of a protocol ID on a stream.
- [`libp2p_stream_open`](#function-libp2p_stream_open): opens an outbound stream.
- [`libp2p_gs_proposal`](#function-libp2p_gs_proposal): gives the gossipsub proposal of a stream.
- [`libp2p_stream_propose`](#function-libp2p_stream_propose): queues the current proposal of a stream.
- [`libp2p_stream_is_proposal`](#function-libp2p_stream_is_proposal): tells whether the answer is the proposal.
- [`libp2p_stream_find_proto`](#function-libp2p_stream_find_proto): finds the application protocol a message names.
- [`libp2p_stream_data`](#function-libp2p_stream_data): handles bytes of a stream.
- [`libp2p_stream_abort`](#function-libp2p_stream_abort): resets a stream from this side.
- [`libp2p_stream_reset`](#function-libp2p_stream_reset): marks a stream for reset.
- [`libp2p_stream_ms`](#function-libp2p_stream_ms): handles one multistream message of a stream.
- [`libp2p_stream_remote_fin`](#function-libp2p_stream_remote_fin): handles the end of the peer side.
- [`libp2p_on_open_stream`](#function-libp2p_on_open_stream): handles OPEN_STREAM.
- [`libp2p_app_stream`](#function-libp2p_app_stream): finds the application stream of a handle.
- [`libp2p_on_stream_write`](#function-libp2p_on_stream_write): handles STREAM_WRITE.
- [`libp2p_on_stream_close`](#function-libp2p_on_stream_close): handles STREAM_CLOSE.
- [`libp2p_on_stream_reset`](#function-libp2p_on_stream_reset): handles STREAM_RESET.
- [`libp2p_stream_append`](#function-libp2p_stream_append): queues a prepared chunk on a stream.

### Types

- [`Stream`](#type-stream): the slot of one stream.
- [`OpenStreamEvent`](#type-openstreamevent): a request to open a stream.
- [`StreamWriteEvent`](#type-streamwriteevent): bytes for a stream.
- [`StreamCloseEvent`](#type-streamcloseevent): closes its side of a stream.
- [`StreamResetEvent`](#type-streamresetevent): resets a stream.
- [`StreamInboundAction`](#type-streaminboundaction): a stream the peer opened.
- [`StreamOpenedAction`](#type-streamopenedaction): a stream we opened is ready.
- [`StreamFailedAction`](#type-streamfailedaction): a stream we asked for did not open.
- [`StreamDataAction`](#type-streamdataaction): bytes from a stream.
- [`StreamEofAction`](#type-streameofaction): the peer closed its side of a stream.
- [`StreamResetAction`](#type-streamresetaction): a stream ended abnormally.

### Constants

- `LIBP2P_CONN_STREAMS`: streams of one connection.
- `LIBP2P_MAX_PROPOSALS`: protocols one OPEN_STREAM may propose.
- `LIBP2P_MAX_PROTOCOL`: bytes of a protocol ID, without the newline.

## Spec

- Document: [connections/README.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/connections/README.md), libp2p/specs at commit c750236.
- Section: Opening New Streams Over a Connection, Protocol Negotiation; streams for the request/response protocols of the consensus client ([p2p-interface.md](https://github.com/ethereum/consensus-specs/blob/313cbfe561517a81eb11607fea7c6985e562eaa9/specs/phase0/p2p-interface.md), consensus-specs at commit 313cbfe), which the application runs on the stream events.

## Function `libp2p_stream_index`

Gives the slot index of a stream record from its state-relative byte offset.

### Signature

```
libp2p_stream_index(state, offset, index) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | The well-formed portable State value |
| `offset` | input | A little-endian u64 byte offset from the beginning of State |
| `index` | output | A little-endian u64 stream slot index |

### Function does

- Divides the difference between `offset` and the stream table start at State byte 1312 by the 368-byte stream stride. Writes all eight bytes of the index and returns status 0.
- Accepts offsets of the form `start + 368 * index` for a slot less than the table count at State byte 1320. The complete table fits in State, starts at or beyond byte 2008, and has at most 1048576 records. The internal callers supply matching offsets by subtracting the State base from a live record address. Offsets outside this form are outside the input contract.
- Requires an independently readable State and input word and a separate writable output word. All three pointers are 8-byte aligned, and their ranges fit the native address space. The execution reads only the State table start and the input word.
- Allows a finite number of peer byte writes outside the code, State, argument words and active return data. The access addresses and instruction path depend only on public call placement.

### Function never

- Reads stream payload or generation, changes State or its input word, or calls the OS.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_index`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). Status uses the normal integer return register, and all three arguments are explicit pointers.
- Argument order: `state`, `offset`, `index`.

## Function `libp2p_stream_at`

Gives the state-relative byte offset of an indexed stream record.

### Signature

```
libp2p_stream_at(state, index, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | The well-formed portable State value |
| `index` | input | A little-endian u64 stream slot index |
| `offset` | output | A little-endian u64 state-relative byte offset |

### Caller must

- Supply 8-byte-aligned buffers. Provide the readable extent of the State from its allocation and supply a readable eight-byte index and a writable eight-byte result.
- Establish that the stream-table offset and count describe the aligned stream part of the State beyond its 2,008-byte fixed header and that the complete table fits within the State extent. The index is strictly less than that count. The stream table has at most 1,048,576 records, each 368 bytes wide.
- Keep both inputs stable through return. Keep the output disjoint from the inputs, code and return storage. Peers may access separately owned disjoint storage.
- Treat buffer addresses and return control as public. The table offset and index may be disclosed through the result.

### Function does

- Read the index and the stream-table offset in State bytes 1312–1319. Compute the table offset plus 368 times the index, write it to the result and return status zero. The caller-established table extent bounds the complete selected record and the arithmetic.
- Preserve all input bytes. The function reads no stream record and performs no OS action.

### Limits

The leaf allocates zero private stack bytes. An x86-64 return consumes the existing eight-byte return slot.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_at`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `index`, `offset`.

### Reference

[Peer slot offset reference](../../lean/Reference/StreamAt.lean).

## Function `libp2p_stream_conn`

Gives the State-relative byte offset of the connection that owns a stream.

### Signature

```
libp2p_stream_conn(state, stream_offset, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | 8-byte-aligned initialized State extent |
| `stream_offset` | input | 8-byte-aligned little-endian u64 offset to the start of a live [`Stream`](#type-stream) record |
| `result` | output | 8-byte-aligned writable buffer for one little-endian u64 connection offset |

### Function does

- Reads the stream record's owning connection index and the State's connection table start. Writes the connection table start plus 1680 times the index and returns status zero.
- Requires both table starts to be eight-byte aligned and past the fixed State header. The full stream and connection tables must to fit without address wraparound in the independently readable State extent. The stream offset identifies a complete record within the configured stream count. Its owning connection index is below the configured connection count. These configured counts are bounded by 1048576 streams and 65536 connections.
- Treats the stream offset and call addresses as public. State and the input word remain unchanged. The output word is disjoint from State, the input word, code and return storage. Concurrent accesses require disjoint memory and their own permissions.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_conn`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). Callers reconstruct a native connection address by adding the returned offset to their State address.
- Argument order: `state`, `stream_offset`, `result`.

## Function `libp2p_stream_handle`

### Signature

```
libp2p_stream_handle(state, stream_offset, handle_out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Aligned initialized [State](node.md#type-state) buffer containing the selected stream |
| `stream_offset` | input | Separate aligned little-endian 64-bit offset from State to the selected [Stream](#type-stream) record |
| `handle_out` | output | Separate aligned eight-byte [Handle](node.md#type-handle) buffer |

### Function does

- Writes the generation in the upper 32 bits and the slot index in the lower 32 bits, in little-endian order.
- Returns status zero.

### Function never

- Changes State or makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 including the return address, 48 bytes on ARM64, and 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_handle`, local to its object.
- Convention: the explicit-buffer core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `stream_offset`, `handle_out`.

## Function `libp2p_stream_new`

Takes the first free stream slot on a connection and returns status zero.

### Signature

```
libp2p_stream_new(state, request, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Node state buffer containing the connection and stream tables |
| `request` | input | Three consecutive u64 words holding the connection offset from the state base, the muxer stream ID and the local flag |
| `out` | output | One u64 word for the stream offset from the state base, or zero |

### Caller must

- Supply disjoint, eight-byte aligned buffers and a valid connection slot. Set the local flag to 1 when this side opens the stream and 0 otherwise.
- Supply a live count at most `LIBP2P_CONN_STREAMS` and a list head that is either the all-ones sentinel or the index of a nonvacant stream.

### Function does

- If the count is 256 or all slots are occupied, writes zero to `out` and leaves the state unchanged.
- Otherwise increments the slot generation modulo 2³², clears its payload and initializes the negotiating stream with full yamux windows in both directions.
- Prepends the slot to the connection list, updates the old head’s back-link when present, increments the live count and writes the new offset to `out`.

### Function never

- Makes an OS call.

### Limits

- Its own stack frame uses 80 bytes on each ISA, including the return address on x86-64.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_new`, local to its object.
- The function uses the core ABI in section 6 of ARCHITECTURE.md. It receives the three pointers in the order `state`, `request`, `out` and returns status zero on every path.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/stream-new.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.StreamNew.ARM64.equal`](../../lean/Proofs/StreamNewARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamNewARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamNew.X86_64.equal`](../../lean/Proofs/StreamNewX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamNewX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamNew.RISCV64.equal`](../../lean/Proofs/StreamNewRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamNewRISCV64Equal.lean) | Linux |

## Function `libp2p_stream_free`

Releases a live stream slot and the allocations it owns.

### Signature

```
libp2p_stream_free(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Node state buffer including connection, stream and peer tables and the heap |
| `request` | input | Twenty u64 words describing the stream before release |

### Caller must

- Supply disjoint, eight-byte aligned buffers and a live slot on the connection’s stream list. The queue, RPC and proposal blocks must have distinct nonzero offsets when present.
- Snapshot the stream offset, RPC and proposals heap offsets, stream index, connection offset, predecessor link offset, successor link offset and gossip peer offset. Use the connection head for the first link of the list and zero for absent successor or peer offsets. All offsets are relative to the state base.
- Follow these with the flags, queue tail, queued byte count, generation, next and previous indices, live count, drain cursor and current frame index. When there is a gossip peer, the final three words hold its outbound index, inbound index and flags.
- Maintain the [table, list and heap invariants](../../lean/Requirements/StreamFree.lean) throughout the snapshot and give the function exclusive access to the state.

### Function does

- Releases the queue through stream reset, then frees the RPC and proposals allocations. Restores the retired slot’s flags, queue tail and queued byte count and clears the used bit while retaining the generation.
- Repairs both links, decrements the live count and clears the drain cursor and current frame index when they name this stream.
- For a gossip stream with a peer, clears each matching stream index. A matching outbound index also clears the peer’s gossip readiness bits.
- Returns status zero.

### Function never

- Makes an OS call.

### Effects

- Handles of the stream stop working.

### Limits

- The function’s own frame uses 32 bytes on each ISA, including the return address on x86-64. The queue determines the number of heap releases.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_free`, local to its object.
- Uses the core ABI in section 6 of ARCHITECTURE.md and receives pointers to `state` and `request` in that order.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/stream-free.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.StreamFree.ARM64.equal`](../../lean/Proofs/StreamFreeARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamFreeARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamFree.X86_64.equal`](../../lean/Proofs/StreamFreeX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamFreeX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamFree.RISCV64.equal`](../../lean/Proofs/StreamFreeRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamFreeRISCV64Equal.lean) | Linux |

## Function `libp2p_stream_kill`

Ends a stream immediately and reports a lost application stream or failed open when space permits.

### Signature

```
libp2p_stream_kill(state, request, actions) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Node state buffer with the connection, stream and peer tables and heap |
| `request` | input | The twenty words of the [release snapshot](#function-libp2p_stream_free), followed by the current u64 stream handle and u64 failure reason |
| `actions` | state | A writable action list with the size, offset and byte count in its first three u64 words |

### Caller must

- Supply aligned, disjoint buffers and satisfy the [stream release requirements](#function-libp2p_stream_free). Pack the generation above the 32-bit stream index in the handle.
- Supply a list with eight-byte aligned offset and count, at least 24 bytes before the contents and a used range that fits the size. Keep the list private until publication.

### Function does

- Reports a previously announced application stream with a 24-byte STREAM_RESET containing its handle, unless both the sent and received FIN flags are set.
- Reports a local stream still negotiating an application protocol with a 32-byte STREAM_FAILED containing the original tag and the supplied reason.
- Leaves the action list unchanged if the applicable record cannot fit or no report is due. Otherwise appends one complete record.
- Frees the stream and returns status zero in all cases.

### Function never

- Makes an OS call.

### Effects

- Invalidates the stream handle and transfers the queue, RPC and proposal allocations back to the heap. The enclosing operation owns the action list and its publication.

### Limits

- Uses a 16-byte frame on each ISA, including the x86-64 return address. The queue length bounds the number of heap releases.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_kill`, local to its object.
- Uses the section 6 core ABI with pointers to `state`, `request` and `actions` in that order.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/stream-kill.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.StreamKill.ARM64.equal`](../../lean/Proofs/StreamKillARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamKillARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamKill.X86_64.equal`](../../lean/Proofs/StreamKillX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamKillX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamKill.RISCV64.equal`](../../lean/Proofs/StreamKillRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamKillRISCV64Equal.lean) | Linux |

## Function `libp2p_stream_failed`

Appends a STREAM_FAILED action for an outbound application stream.

### Signature

```
libp2p_stream_failed(actions, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `actions` | state | [ByteList](node.md#type-bytelist) of actions |
| `request` | input | Three little-endian u64 words giving STREAM_FAILED (12), the original stream tag and the failure reason |

### Returns

- `OK` if at least 32 bytes remain. Otherwise returns `BUFFER_TOO_SMALL` and leaves the entire list unchanged.

### Caller must

- Own the complete eight-byte-aligned list exclusively. Its size word must match the accessible extent. The offset is at least 24. Both offset and used count are multiples of eight whose sum fits in the list.
- Supply a separate readable eight-byte-aligned 24-byte request, taking the tag from the stream before releasing it. The kind must be 12.
- Keep both buffers live throughout the call and separate from the code, return path and callee stack. Concurrent writers may only access disjoint memory.

### Function does

- Checks capacity and appends the size 32, kind 12, tag and reason in that order. Increases the used count by 32 on success.

### Function never

- Modifies any preceding record, trailing space, request byte or list header field other than the count.
- Reads old payload data, retains a pointer, makes a nested call or performs an OS operation.

### Effects

- The enclosing step owns the record until publication and handles delivery and rollback. The helper transfers no ownership. A full list leaves cleanup with the caller.

### Limits

- At most 20 modeled instructions on x86-64 and ARM64 and 19 on RISC-V. The only stack access is the eight-byte return slot on x86-64.
- Addresses and list dimensions are public. The trace does not depend on the tag or reason. The timing model assumes fixed latency for scalar operations at the same addresses. The caller controls invocation timing and publication.

### ABI

- Role: L0.
- The symbol `libp2p_stream_failed` is local to the core object. Pass pointers to `actions` and `request` in that order and return a u64 status under the section 6 core ABI.

### Reference

- The [Lean reference](../../lean/Reference/StreamFailed.lean) implements the [pinned failure action](https://github.com/bitminetech/asm-libp2p/blob/66d2c0f8a4a99ef285f8041ad337fc41befea8c7/docs/reference/streams.md#function-libp2p_stream_failed). The [refinement proof](../../lean/Proofs/StreamFailedReference.lean) establishes the status and complete memory transformation for the common fixed-size record writer.

### Proofs

- [Libp2p.StreamFailed.X86_64.equal](../../lean/Requirements/StreamFailedX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.StreamFailed.ARM64.equal](../../lean/Requirements/StreamFailedARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.StreamFailed.RISCV64.equal](../../lean/Requirements/StreamFailedRISCV64Equal.lean) covers Linux.
- The [linked checker](../../verification/stream-failed/check-linked.py) binds each production and vector image and rejects unexpected incoming branches. Stream termination now builds the failure record directly, so the standalone helper currently has no production callers. The loader must preserve the checked instructions, ordinary RAM mapping and return path. The RISC-V profile permits instruction fetch up to two bytes past the final instruction.

### Test vectors

- The [Lean](../../verification/stream-failed/ReferenceVectors.lean) and [assembly](../../verification/stream-failed/vectors.c) vectors cover 1,320 combinations of tags, reasons, offsets, counts and capacities, including exact fits and one-byte shortages.

## Function `libp2p_stream_queue`

Appends one send chunk to a stream.

### Signature

```
libp2p_stream_queue(state, request, source) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Exclusive node state through the end of its heap |
| `request` | state | Three aligned u64 words holding a zero result slot, byte count and state-relative [stream](#type-stream) offset |
| `source` | input | Arbitrary bytes with an independently established readable extent covering the count |

### Returns

- Returns 0 on success, including an empty request. Returns 1 (`BUFFER_TOO_SMALL`) if no free block can hold the bytes and both headers.

### Caller must

- Supply separate aligned buffers, private stack space, a well-formed queue and [allocator metadata](gossipsub.md#function-libp2p_gs_alloc). Maintain exclusive access and meet the [entry requirements](../../lean/Requirements/StreamQueue.lean).
- Ensure the sum of the pending and requested counts fits u64. Keep the stream slot before the heap and any existing tail in a live chunk separate from free blocks.
- Treat addresses, length and queue and allocator metadata as public. Protect the payload and its copy according to the stream's confidentiality policy.

### Function does

- Leaves both state buffers unchanged for an empty request or allocation failure.
- For a nonempty success, records the new chunk offset in the first request word, links the chunk at the head of an empty queue or after the current tail, updates the tail and pending byte count and copies the complete input into the chunk.

### Function never

- Changes the input, count or stream offset, retains a borrowed pointer, sends a packet or makes an OS call.

### Effects

- The stream owns the allocated chunk on success. The caller still owns the input.

### Limits

- A nonempty request needs a free block covering the count plus 40 bytes. The allocator rounds the required size up to a power of two with a minimum of 64 bytes.
- At most 2640 modeled instructions plus six per byte.
- Stack of its own including the incoming return address on x86-64 uses 64 bytes on x86-64, 48 bytes on ARM64 and 32 bytes on RISC-V. The call to `libp2p_gs_alloc` needs eight additional bytes on x86-64.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_queue`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `source`.

### Reference

- [Queue update](../../lean/Reference/StreamQueue.lean) and [model assumptions](../models/stream-queue.md).

### Proofs

- `equal` establishes the queue update, capacity failure, preservation, trace and resource claims for [x86-64](../../lean/Requirements/StreamQueueX86_64Equal.lean), [ARM64](../../lean/Requirements/StreamQueueARM64Equal.lean) and [RISC-V](../../lean/Requirements/StreamQueueRISCV64Equal.lean).
- The registered theorems are [X86_64.equal](../../lean/Proofs/StreamQueueX86_64Equal.lean), [ARM64.equal](../../lean/Proofs/StreamQueueARM64Equal.lean) and [RISCV64.equal](../../lean/Proofs/StreamQueueRISCV64Equal.lean) in `Libp2p.StreamQueue`.

## Function `libp2p_stream_ms_out`

Frames a byte slice and queues it on a stream.

### Signature

```
libp2p_stream_ms_out(state, request, source) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Exclusive node state including the stream and heap |
| `request` | input | Two aligned little-endian u64 words containing the [stream](#type-stream) offset in state and the byte count |
| `source` | input | Raw bytes, including any newline supplied by the caller |

### Returns

- Returns 0 after queueing the frame. Returns 1 (`BUFFER_TOO_SMALL`) on allocation failure.

### Caller must

- Supply separate aligned buffers with independent accessible extents. The source covers the request count of 0 to 134 bytes. Provide private stack space, a live stream, a valid send queue and heap, and enough room in the pending byte counter for the frame.
- Establish the [entry requirements](../../lean/Requirements/StreamMsOut.lean) and [model assumptions](../models/stream-ms-out.md).

### Function does

- Encodes the byte count as an unsigned varint before the exact input and gives the complete frame to [the stream queue](#function-libp2p_stream_queue). An empty slice produces one zero byte.
- Leaves the node state unchanged on allocation failure.

### Function never

- Changes the input, appends a newline, retains either input pointer, publishes a partial frame or makes an OS call.

### Effects

- On success the stream owns the new send chunk. The caller retains the request and source.

### Limits

- For n input bytes and f framed bytes, f is at most 136. The modeled instruction bound is 2700 + 6n + 6f on ARM64 and x86-64 and 2700 + 7n + 6f on RISC-V.
- Including nested calls and the incoming x86-64 return address, the stack bounds are 296 bytes on x86-64, 240 on ARM64 and 224 on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_ms_out`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `source`.

### Reference

- [Message framing and queueing](../../lean/Reference/StreamMsOut.lean) and [model assumptions](../models/stream-ms-out.md).

### Proofs

- `equal` covers framing, queue updates and failure, preservation, traces and resource bounds for [x86-64](../../lean/Requirements/StreamMsOutX86_64Equal.lean), [ARM64](../../lean/Requirements/StreamMsOutARM64Equal.lean) and [RISC-V](../../lean/Requirements/StreamMsOutRISCV64Equal.lean).
- The registered theorems are [X86_64.equal](../../lean/Proofs/StreamMsOutX86_64Equal.lean), [ARM64.equal](../../lean/Proofs/StreamMsOutARM64Equal.lean) and [RISCV64.equal](../../lean/Proofs/StreamMsOutRISCV64Equal.lean) in `Libp2p.StreamMsOut`.

## Function `libp2p_stream_ms_proto`

Queues one multistream proposal from the stream's protocol list.

### Signature

```
libp2p_stream_ms_proto(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Exclusive node state including the stream, its proposals and the heap |
| `request` | input | Two aligned little-endian u64 offsets in state, first the [stream](#type-stream) and then its protocol entry |

### Returns

- Returns 0 after queueing the frame. Returns 1 (`BUFFER_TOO_SMALL`) when no free block can hold it.

### Caller must

- Establish independent bounds for both aligned buffers, keep them separate and provide private stack space. The protocol entry occupies 136 bytes including a u64 count of at most 128 followed by the ID without a terminating newline.
- Supply a live proposal entry and stream, valid heap and queue metadata, and space in the pending byte counter for the frame. Meet the [entry requirements](../../lean/Requirements/StreamMsProto.lean) and [model assumptions](../models/stream-ms-proto.md).

### Function does

- Encodes the length of the ID plus one as an unsigned varint, followed by the ID and a newline. Queues the complete frame through [the stream queue](#function-libp2p_stream_queue).
- Leaves the node state unchanged on allocation failure.

### Function never

- Changes the request, retains the borrow, writes a partial chunk, sends data directly or makes an OS call.

### Effects

- On success the stream owns the new send chunk. The caller keeps the proposal entry.

### Limits

- For an ID of n bytes and a frame of f bytes, f is at most 131. The modeled instruction bound is 2700 + 6n + 6f on ARM64 and x86-64 and 2700 + 7n + 6f on RISC-V.
- Including nested calls and the incoming x86-64 return address, the stack bounds are 296 bytes on x86-64, 240 on ARM64 and 224 on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_ms_proto`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`.

### Reference

- [Protocol framing and queueing](../../lean/Reference/StreamMsProto.lean) and [model assumptions](../models/stream-ms-proto.md).

### Proofs

- `equal` covers encoded bytes, queue updates and failure, preservation, traces and resource bounds for [x86-64](../../lean/Requirements/StreamMsProtoX86_64Equal.lean), [ARM64](../../lean/Requirements/StreamMsProtoARM64Equal.lean) and [RISC-V](../../lean/Requirements/StreamMsProtoRISCV64Equal.lean).
- The registered theorems are [X86_64.equal](../../lean/Proofs/StreamMsProtoX86_64Equal.lean), [ARM64.equal](../../lean/Proofs/StreamMsProtoARM64Equal.lean) and [RISCV64.equal](../../lean/Proofs/StreamMsProtoRISCV64Equal.lean) in `Libp2p.StreamMsProto`.

## Function `libp2p_stream_open`

Opens an outbound stream and queues the multistream header and first protocol proposal.

### Signature

```
libp2p_stream_open(state, request, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Pointer to the node state |
| `request` | input | Pointer to five consecutive u64 words |
| `out` | output | Pointer to one u64 word for the state-relative stream offset |

| Request byte offset | Field | Meaning |
|---|---|---|
| 0 | `conn` | State-relative offset of the owning [connection](connections.md#type-connection) |
| 8 | `target` | 2 for GossipSub or 3 for an application stream |
| 16 | `tag` | OPEN_STREAM tag, zero for GossipSub |
| 24 | `proposals` | State-relative offset of an owned array of [protocol entries](node.md#type-protocolentry), zero for GossipSub |
| 32 | `count` | Number of proposals, including enabled protocol versions for GossipSub |

### Returns

- Status `0` means the operation completed. The output is the stream offset on success or zero on slot or queue exhaustion.

### Caller must

- Supply aligned, disjoint buffers and exclusive state access. The connection, slot table, proposal count and heap ownership must satisfy the [entry conditions](../../lean/Requirements/StreamOpen.lean).
- For an application stream, transfer an allocated proposal block with one to `LIBP2P_MAX_PROPOSALS` entries. For GossipSub, supply the number of enabled versions.

### Function does

- Reserves the next local stream ID before allocation. Yamux advances by two and mplex by one, with unsigned wrap. QUIC starts at zero and leaves the ID counter unchanged until the transport reports the handle.
- Creates a local stream with the opening flag, target, tag and proposal list. Queues the multistream header, then the first proposal.
- Frees the proposal block directly when no slot is available. On either queue failure, releases the new stream and its owned resources.

### Function never

- Modifies the request, retains the output address or makes an OS call.

### Effects

- Consumes the proposal block on every path. A successful stream owns it. A failed attempt can consume a muxer ID. A retry requires a fresh application proposal block.

### Limits

- The local frame uses 208 bytes on ARM64 and RISC-V and 240 bytes on x86-64 including the return address. The [model](../models/stream-open.md) reserves another 1,024 bytes for nested calls and gives branch-specific instruction bounds.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_open`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `out`.

### Reference

- The [Lean reference](../../lean/Reference/StreamOpen.lean) composes stream allocation, header and proposal queueing, and cleanup. The [model](../models/stream-open.md) lists the public inputs and caller obligations.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/stream-open.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.StreamOpen.ARM64.equal`](../../lean/Proofs/StreamOpenARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamOpenARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamOpen.X86_64.equal`](../../lean/Proofs/StreamOpenX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamOpenX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamOpen.RISCV64.equal`](../../lean/Proofs/StreamOpenRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamOpenRISCV64Equal.lean) | Linux |

## Function `libp2p_gs_proposal`

Selects the protocol ID for an outbound Gossipsub proposal.

### Signature

```
libp2p_gs_proposal(config: *Config, index: *u64, proposal: *[16]u8) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | Borrowed validated node configuration, aligned to 8 bytes |
| `index` | input | Proposal index, unsigned 64-bit little-endian word aligned to 8 bytes |
| `proposal` | output | Writable 16-byte buffer aligned to 8 bytes, disjoint from the inputs |

### Function does

- Selects `/meshsub/1.3.0` when enabled, then `/meshsub/1.2.0` when enabled, then `/meshsub/1.1.0`, starting at index zero. Indexes past the enabled list also select `/meshsub/1.1.0`.
- Requires the validated flag pairs (0,0), (1,0), or (1,1) for v1.2 and v1.3. The flag words are at byte offsets 640 and 688. Every unsigned 64-bit index is accepted.
- Writes the 14 UTF-8 protocol-ID bytes, a newline, and one zero padding byte. The proposal queue uses the first 15 bytes. The reply comparison checks the 14-byte ID after the stream decoder has validated the newline. The caller supplies the multistream-select length prefix.
- Both `libp2p_stream_propose` and `libp2p_stream_ms` pass the node configuration and stream index with a private stack output buffer.

The checked reference uses the pinned leanp2p v1.1 ID and the pinned libp2p v1.2 and v1.3 IDs. The consensus protocol negotiation requirement provides exact matching and supports preferring newer versions. The pinned local configuration and stream contracts define the flag dependency, proposal ordering, and v1.1 fallback. [leanp2p v1.1 ID](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Constants.lean#L29-L30) · [GossipSub v1.2 ID](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.2.md#protocol-id) · [GossipSub v1.3 ID](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.3.md#protocol-id) · [Multistream-select framing](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/connections/README.md#multistream-select) · [Consensus protocol negotiation](https://github.com/ethereum/consensus-specs/blob/313cbfe561517a81eb11607fea7c6985e562eaa9/specs/phase0/p2p-interface.md#protocol-negotiation) · [Local proposal contract](https://github.com/bitminetech/asm-libp2p/blob/b87402288ebcf808e6df3568079d453a60935f40/docs/reference/streams.md#function-libp2p_gs_proposal) · [Local flag layout](https://github.com/bitminetech/asm-libp2p/blob/b87402288ebcf808e6df3568079d453a60935f40/docs/reference/node.md#L1459-L1470)

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Buffer addresses, configuration flags, and the index are public. The literal reads select a row using those inputs.

### ABI

- Role: L0.
- Symbol: `libp2p_gs_proposal`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with status zero on success.
- Argument order: `config`, `index`, `proposal`.

## Function `libp2p_stream_propose`

Queues the current proposal of an outbound stream.

### Signature

```
libp2p_stream_propose(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Exclusive node state with the stream, configuration, proposal entries and heap |
| `request` | input | One aligned little-endian u64 containing the state-relative [stream](#type-stream) offset |

### Returns

- Returns 0 when the complete proposal is queued. Returns 1 (`BUFFER_TOO_SMALL`) when no suitable chunk is available.

### Caller must

- Provide separate aligned buffers with independent accessible extents, private stack space and a live outbound stream with a valid proposal index.
- Establish the [entry requirements](../../lean/Requirements/StreamPropose.lean) and [model assumptions](../models/stream-propose.md), including valid configuration flags, the selected application ID when present, heap separation and sufficient headroom in the queue byte counter.

### Function does

- For a zero proposal list offset, selects the configured [Gossipsub proposal](#function-libp2p_gs_proposal) for this index and queues its 15 bytes using [message framing](#function-libp2p_stream_ms_out).
- Otherwise locates the indexed 136-byte protocol entry and [frames the ID with a newline](#function-libp2p_stream_ms_proto).
- Preserves the entire node state if allocation fails.

### Function never

- Advances the index, changes the request, retains a borrowed buffer, publishes a partial proposal or invokes an OS service.

### Effects

- The stream owns the new queue chunk on success. No external work survives return.

### Limits

- The modeled instruction count including callees is at most 4600 on ARM64 and x86-64 and 4700 on RISC-V.
- Including callees and the incoming x86-64 return address, the stack bounds are 376 bytes on x86-64, 304 on ARM64 and 288 on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_propose`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`.

### Reference

- [Proposal selection and queueing](../../lean/Reference/StreamPropose.lean) and [model assumptions](../models/stream-propose.md).

### Proofs

- `equal` covers selection, framing, queue changes and failure, ABI, memory, timing, traces and resource bounds for [x86-64](../../lean/Requirements/StreamProposeX86_64Equal.lean), [ARM64](../../lean/Requirements/StreamProposeARM64Equal.lean) and [RISC-V](../../lean/Requirements/StreamProposeRISCV64Equal.lean).
- The registered theorems are [X86_64.equal](../../lean/Proofs/StreamProposeX86_64Equal.lean), [ARM64.equal](../../lean/Proofs/StreamProposeARM64Equal.lean) and [RISCV64.equal](../../lean/Proofs/StreamProposeRISCV64Equal.lean) in `Libp2p.StreamPropose`.

## Function `libp2p_stream_is_proposal`

Checks whether a framed reply echoes the stream's current protocol ID.

### Signature

```
libp2p_stream_is_proposal(expected, message, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `expected` | input | Protocol ID record with a little-endian u64 length and a fixed 16-byte or 128-byte payload |
| `message` | input | 152 bytes beginning at `S_MS_LEN` in a [stream slot](#type-stream) |
| `result` | output | One little-endian u64 boolean |

### Returns

- Returns status 0 for both matches and mismatches.

### Caller must

- Keep both inputs stable and readable. Provide exclusive write access to the result, disjoint from both inputs, return storage and code. Align each buffer to eight bytes and ensure each extent fits without wrap.
- Select the current [application entry](node.md#type-protocolentry) or prepare the current [Gossipsub ID](#function-libp2p_gs_proposal) in the compact record. The length excludes the newline and is between one and the payload capacity. The compact record holds the 14-byte ID followed by the newline and padding.
- Supply a complete message with a u64 held byte count at offset 0, u64 prefix length at offset 8 and 136 bytes at offset 16. The held count exceeds the prefix length, is at most 136 and includes the validated final newline.

### Function does

- Writes 1 exactly when the bytes between the prefix and newline equal the expected ID in length and content. Writes 0 otherwise.

### Function never

- Modifies either input, inspects unused room, calls another function or performs I/O.

### Effects

- Overwrites the full result. The caller uses it to accept the protocol or process a rejection.
- Addresses, lengths and compared protocol IDs are public. The comparison is independent of the prefix contents, padding and unrelated state.

### Limits

- With `m` bytes between prefix and newline, at most `10m + 24` instructions per ISA.
- The return address uses eight stack bytes on x86-64. ARM64 and RISC-V use no stack space.

### ABI

- Role: L0.
- Local symbol `libp2p_stream_is_proposal` uses the Section 6 core ABI. Argument order is `expected`, `message`, `result`.

### Reference

- The [Lean reference](../../lean/Reference/StreamIsProposal.lean) uses [EthLib byte slices](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Bytes.lean), the [pinned proposal requirement](https://github.com/bitminetech/asm-libp2p/blob/c2c14de04057f3fb53b67b9bfd1f142461e1371d/docs/reference/streams.md#function-libp2p_stream_is_proposal) and [protocol entry layout](https://github.com/bitminetech/asm-libp2p/blob/c2c14de04057f3fb53b67b9bfd1f142461e1371d/docs/reference/node.md#type-protocolentry).

### Proofs

- `equal` covers exact echo comparison, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/stream-is-proposal.md).
- The [reference](../../verification/stream-is-proposal/ReferenceVectors.lean) and [direct vectors](../../verification/stream-is-proposal/vectors.c) cover 4,272 cases across both record capacities, four prefix lengths, every fitting reply length and first, middle and final byte mismatches.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.StreamIsProposal.ARM64.equal`](../../lean/Proofs/StreamIsProposalARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamIsProposalARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamIsProposal.X86_64.equal`](../../lean/Proofs/StreamIsProposalX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamIsProposalX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamIsProposal.RISCV64.equal`](../../lean/Proofs/StreamIsProposalRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamIsProposalRISCV64Equal.lean) | Linux |

## Function `libp2p_stream_find_proto`

Finds the first configured application protocol named by a complete multistream message.

### Signature

```
libp2p_stream_find_proto(state, message, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Initialized node state with its configured [protocol entries](node.md#type-protocolentry) |
| `message` | input | 152 bytes starting at `S_MS_LEN` in the [stream slot](#type-stream) |
| `result` | output | One little-endian u64 index or `NONE` |

### Returns

- Status 0, including when the table is empty or there is no match.

### Caller must

- Supply eight-byte aligned buffers with nonwrapping extents. The message may be inside state. Keep both inputs stable and give the function exclusive access to the result, disjoint from both inputs, code and return storage.
- Supply a validated protocol table. Its aligned state-relative offset and entry count are at bytes 1448 and 1456. At most 64 entries of 136 bytes each fit within state. The first word of each entry gives the length of its ID in bytes, from 1 to 128.
- Provide a complete message with its held byte count at offset 0, prefix length at offset 8 and 136-byte buffer at offset 16. The held count exceeds the prefix length, is at most 136 and includes the trailing newline.

### Function does

- Compares the bytes after the prefix and before the newline with each configured ID in order. A match requires equal lengths and equal bytes.
- Writes the zero-based index of the first match. Writes `NONE` if no entry matches.

### Function never

- Changes the inputs, reads the unused byte capacity to decide a match, calls a callee or performs I/O.

### Effects

- Overwrites all eight bytes of `result`. The caller uses the index for the accepted protocol or sends the multistream rejection on a miss.
- Addresses, table geometry, prefix length and the proposed and configured IDs with their lengths are public. Prefix contents, padding and unrelated state are outside the comparison.

### Limits

- For `n` configured entries and `m` proposed ID bytes, at most `(10m + 11)n + 16` instructions on ARM64, `(8m + 10)n + 15` on x86-64 and `(8m + 8)n + 15` on RISC-V.
- The return address uses eight stack bytes on x86-64. ARM64 and RISC-V use no stack space.

### ABI

- Role: L0.
- Local symbol `libp2p_stream_find_proto` uses the Section 6 core ABI. Argument order is `state`, `message`, `result`.

### Reference

- The [Lean reference](../../lean/Reference/StreamFindProto.lean) uses [EthLib byte slices](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Bytes.lean), the [pinned lookup requirement](https://github.com/bitminetech/asm-libp2p/blob/269a4a32ae691398be066171b57fef73e7294eee/docs/reference/streams.md#function-libp2p_stream_find_proto) and [protocol entry layout](https://github.com/bitminetech/asm-libp2p/blob/269a4a32ae691398be066171b57fef73e7294eee/docs/reference/node.md#type-protocolentry).

### Proofs

- `equal` covers first-match lookup, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/stream-find-proto.md).
- The [reference](../../verification/stream-find-proto/ReferenceVectors.lean) and [direct vectors](../../verification/stream-find-proto/vectors.c) cover 8,544 cases with variable prefixes, lengths, table sizes, mismatches and duplicate IDs.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.StreamFindProto.ARM64.equal`](../../lean/Proofs/StreamFindProtoARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamFindProtoARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamFindProto.X86_64.equal`](../../lean/Proofs/StreamFindProtoX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamFindProtoX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamFindProto.RISCV64.equal`](../../lean/Proofs/StreamFindProtoRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamFindProtoRISCV64Equal.lean) | Linux |

## Function `libp2p_stream_data`

Handles bytes of a stream from the muxer.

### Signature

```
libp2p_stream_data(stream, p, n)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | state | [`Stream`](streams.md#type-stream) slot |
| `p` | input | n bytes |
| `n` | input | u64 |

### Function does

- Drops the bytes of a stream that is free, reset or dead.
- Negotiating: multistream messages, with `libp2p_stream_ms`; bytes that are not multistream reset the stream with PROTOCOL.
- Application: one STREAM_DATA with the bytes.
- Gossipsub, the peer's stream: RPCs, with `libp2p_gossip_rx`.
- Other kinds: the bytes are dropped.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_data`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `stream`, `p`, `n`.

## Function `libp2p_stream_abort`

Resets a stream from this side and tells the application.

### Signature

```
libp2p_stream_abort(state, request, actions) → status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Node state including the live stream and its send queue |
| `request` | input | Three aligned u64 words containing the state-relative stream offset, its current handle and a `LIBP2P_REASON_<NAME>` code |
| `actions` | state | Action list with size, offset and byte count |

### Returns

Status zero after resetting the stream, including when the action list has insufficient capacity for a notice.

### Caller must

- Supply disjoint buffers and exclusive access to the state and action list. The stream and its queue must meet the requirements of [stream reset](#function-libp2p_stream_reset).
- Use the handle returned by [stream handle](#function-libp2p_stream_handle) for this slot and a valid action list with an aligned cursor within the buffer.

### Function does

- For a reported application stream, appends a 24-byte STREAM_RESET with the handle if it fits.
- For a locally opened stream still negotiating the application protocol, appends a 32-byte STREAM_FAILED with the original tag and reason if it fits.
- Leaves the action list unchanged in every other case. Then calls `libp2p_stream_reset` with the state and the first word of the request.

### Function never

- Makes an OS call or changes the request.

### Limits

The frame occupies 16 bytes on each ISA, including the return address on x86-64. The call to `libp2p_stream_reset` uses its own stack allowance.

### ABI

- Role: L0.
- The local symbol `libp2p_stream_abort` uses the core ABI in ARCHITECTURE.md section 6 with arguments in signature order.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/stream-abort.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.StreamAbort.ARM64.equal`](../../lean/Proofs/StreamAbortARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamAbortARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamAbort.X86_64.equal`](../../lean/Proofs/StreamAbortX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamAbortX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamAbort.RISCV64.equal`](../../lean/Proofs/StreamAbortRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamAbortRISCV64Equal.lean) | Linux |

## Function `libp2p_stream_reset`

Drops the queue of a stream and marks it to send a reset.

### Signature

```
libp2p_stream_reset(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | [State](node.md#type-state) with a stream and its heap |
| `request` | input | One little-endian u64 giving the stream's byte offset from the state base |

### Returns

- Returns zero after resetting the stream.

### Caller must

- Supply disjoint eight-byte-aligned buffers with accessible extents, clear of private stack storage and executable code. Hold exclusive access to state. The 368-byte [stream record](#type-stream) starts at an aligned offset of at least 1992 and ends before or at the heap base.
- Supply a finite queue of distinct live allocations. The word at stream offset 88 holds its first state-relative payload offset. The first word in each payload holds the next offset. All ones ends the queue.
- Maintain the [heap release](node.md#function-libp2p_heap_free) invariants in queue order. Each block occupies at least 64 bytes.

### Function does

- Reads each next link and installs it as the new head before releasing the old allocation. Marks the tail empty at offset 96 and clears the byte count at offset 104.
- Sets `SF_RST`, clears `SF_REPORTED` and preserves all other bits at offset 24. This also applies to an empty queue.

### Function never

- Reads a link after freeing its allocation, releases an allocation twice, makes an OS call or retains a pointer to the request.

### Effects

- Ends ownership of the queued chunks. The next drain sends RST (yamux) or Reset (mplex) and frees the slot.

### Limits

- For N chunks the instruction bounds including allocator calls are 17 + 942N on x86-64, 20 + 942N on ARM64 and 19 + 942N on RISC-V. At most 2^34 chunks fit.
- Stack use is at most 40 bytes on x86-64 including both return addresses, 48 bytes on ARM64 and 32 bytes on RISC-V. The [model](../models/stream-reset.md) records the assumptions.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_reset`, local to its object.
- Pass the state and request pointers in that order and return a u64 status under the section 6 core ABI.

### Reference

- The [reset reference](../../lean/Reference/StreamReset.lean) implements the [pinned requirement](https://github.com/bitminetech/asm-libp2p/blob/ebb80bd434950dfcd09ecaf2dd4f96d54342b28a/docs/reference/streams.md#function-libp2p_stream_reset) using the [heap release reference](../../lean/Reference/HeapFree.lean).

### Proofs

- [Libp2p.StreamReset.X86_64.equal](../../lean/Requirements/StreamResetX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.StreamReset.ARM64.equal](../../lean/Requirements/StreamResetARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.StreamReset.RISCV64.equal](../../lean/Requirements/StreamResetRISCV64Equal.lean) covers Linux.
- The [linked checker](../../verification/stream-reset/check-linked.py) verifies both callers and the complete reset and heap release images.

## Function `libp2p_stream_ms`

Handles one multistream message of a stream.

### Signature

```
libp2p_stream_ms(stream)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | state | [`Stream`](streams.md#type-stream) slot |

### Function does

- Takes the header first; a stream the peer opened answers it with ours.
- Our stream: the echo of the proposal selects it: STREAM_OPENED for an application stream, or gossipsub starts; "na" moves to the next proposal, and after the last the stream is reset with PROTOCOL.
- A stream the peer opened: "/meshsub/1.1.0", "/meshsub/1.2.0" when `gossipsub_v12` is on, or "/meshsub/1.3.0" when `gossipsub_v13` is on, is selected for gossipsub; "/ipfs/id/1.0.0" gets the Identify message; a protocol of the config is echoed and gives STREAM_INBOUND; anything else gets "na".
- Resets the stream with PROTOCOL when the header is wrong or the answer is neither the proposal nor "na".

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_ms`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `stream`.

## Function `libp2p_stream_remote_fin`

Handles the end of the peer side of a stream.

### Signature

```
libp2p_stream_remote_fin(stream, actions, handle) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | input/output | One 368-byte [Stream](#type-stream) slot |
| `actions` | input/output | Action list with a 24-byte header |
| `handle` | input | One eight-byte stream handle |

### Returns

- Returns `BUFFER_TOO_SMALL` (1) when a required EOF action cannot fit.
- Returns zero otherwise.

### Caller must

- Provide aligned, nonoverlapping buffers with nonwrapping extents.
- Supply the handle of this stream.
- Give the call exclusive access to the stream and action list.
- Supply a valid action header with an aligned byte part and an aligned used count within the declared extent.
- Reserve 24 free bytes to guarantee success.

### Function does

- Leaves a previously received FIN unchanged.
- Marks the peer side closed on first receipt.
- Marks the stream dead if the local FIN was already sent.
- Requests a local FIN for kinds zero and one.
- Appends one 24-byte `STREAM_EOF` action carrying the supplied handle for a reported application stream.

### Function never

- Changes either buffer on failure.
- Emits a second EOF for a duplicate FIN.
- Calls the OS or retains the handle pointer.

### Effects

- Updates only the flags at byte 24 of the stream, the action byte count and the new record.
- Leaves delivery to the enclosing operation after commit.

### Limits

- Executes at most 34 ARM64, 35 x86-64 or 36 RISC-V instructions.
- Uses eight bytes for the x86-64 return address and no private stack storage.

### ABI

- Role: L0.
- Local core symbol `libp2p_stream_remote_fin`.
- Takes pointers in signature order using the core ABI.

### Reference

- [Remote FIN transition](../../lean/Reference/StreamRemoteFin.lean) and [entry and outcome requirements](../../lean/Requirements/StreamRemoteFin.lean).

### Proofs

- `equal` covers the transition, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/stream-remote-fin.md).
- [Reference vectors](../../verification/stream-remote-fin/ReferenceVectors.lean) and [direct vectors](../../verification/stream-remote-fin/vectors.c) cover 12,544 cases.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.StreamRemoteFin.ARM64.equal`](../../lean/Proofs/StreamRemoteFinARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamRemoteFinARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamRemoteFin.X86_64.equal`](../../lean/Proofs/StreamRemoteFinX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamRemoteFinX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.StreamRemoteFin.RISCV64.equal`](../../lean/Proofs/StreamRemoteFinRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/StreamRemoteFinRISCV64Equal.lean) | Linux |

## Function `libp2p_on_open_stream`

Opens an application stream to a connected peer.

### Signature

```
libp2p_on_open_stream(state, event, actions) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Initialized node state with peer, connection and stream tables and a heap |
| `event` | input | [OpenStreamEvent](#type-openstreamevent) with peer handle at byte 16, tag at 24, proposal count at 32 and proposals at 40 |
| `actions` | input/output | Action buffer with extent, record offset and used byte count |

### Returns

- Status 0 means the handler consumed the event. The caller receives a failure record when opening fails and the action buffer has room.

### Caller must

- Supply separate eight-byte aligned buffers with nonwrapping extents. Keep the event readable and stable. Grant exclusive access to state, actions and private stack storage.
- Validate one to four 136-byte proposals. Each protocol name contains 1 to 128 bytes and no newline. Establish the [table, allocator and action invariants](../../lean/Requirements/OnOpenStream.lean) for the selected path.

### Function does

- Looks up the peer and checks that its primary connection is active. Copies the proposals into a heap block and calls [stream_open](#function-libp2p_stream_open) with the application target and the event tag.
- On failure, requests a 32-byte STREAM_FAILED action. It reports NO_PEER for a missing or disconnected peer and LIMIT for allocation or stream-opening failure. If the record fits, it writes the tag and reason.

### Function never

- Modifies the event or makes an OS call.

### Effects and limits

- Opening can change the heap, stream table and connection queues. A full action buffer stays unchanged.
- The handler uses 128 bytes of stack on ARM64 and RISC-V and 160 bytes on x86-64 including the incoming return address. The [model](../models/on-open-stream.md) gives the nested stack and execution bounds.

### ABI

- Role: L0.
- The local symbol `libp2p_on_open_stream` follows the core ABI in Section 6. Its buffer pointers are `state`, `event` and `actions` in that order.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/on-open-stream.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.OnOpenStream.ARM64.equal`](../../lean/Proofs/OnOpenStreamARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnOpenStreamARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnOpenStream.X86_64.equal`](../../lean/Proofs/OnOpenStreamX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnOpenStreamX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnOpenStream.RISCV64.equal`](../../lean/Proofs/OnOpenStreamRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnOpenStreamRISCV64Equal.lean) | Linux |

## Function `libp2p_app_stream`

Finds an application stream that the application knows.

### Signature

```
libp2p_app_stream(state, handleIn, offsetOut) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Initialized [`State`](node.md#type-state) buffer |
| `handleIn` | input | Eight-byte little-endian [`Handle`](node.md#type-handle) |
| `offsetOut` | output | Eight-byte little-endian state offset |

### Returns

- Status `0` for both lookup outcomes.

### Caller must

- Supply eight-byte-aligned buffers and nonoverlapping output, inputs, code and stack.
- Supply the full initialized State extent and exclusive access to the stream table for the call.
- Keep the State geometry, handle and selected record header, kind and flags public.
  Provide a private stack and ordinary memory with stable permissions and mappings.
  Concurrent writes may use disjoint owned memory. See the [model](../models/app-stream.md).

### Function does

- Resolve the handle through [`libp2p_stream`](node.md#function-libp2p_stream). The index must be in range and the generation must match a live slot.
- Write the slot offset when the slot kind is `SK_APP` and `SF_REPORTED` is set. Write zero otherwise.
- Preserve both input buffers. Stream write checks the FIN and reset flags separately.

### Function never

- Never return a native pointer, expose an unreported stream, modify the State or consume the handle.

### Effects

- Write only the result word and private stack. No allocation, callbacks or OS operations.

### Limits

- The nested lookup uses at most 96 private stack bytes on ARM64, 128 on x86-64
  and 64 on RISC-V. On x86-64 the caller also provides the eight-byte return address.
- The modeled paths retire at most 51 ARM64, 48 x86-64 or 60 RISC-V instructions.

### ABI

- Role: L0.
- Symbol: `libp2p_app_stream`, local to its object.
- Convention: Core ABI, ARCHITECTURE.md section 6.
- Argument order: `state`, `handleIn`, `offsetOut`.

### Reference

- [`Libp2p.AppStream.lookup`](../../lean/Reference/AppStream.lean) follows the [pinned application stream lookup requirement](https://github.com/bitminetech/asm-libp2p/blob/56cd861ab39b10cdc59d11b74e8d1f191367bdb4/docs/reference/streams.md#function-libp2p_app_stream) and [stream layout](https://github.com/bitminetech/asm-libp2p/blob/56cd861ab39b10cdc59d11b74e8d1f191367bdb4/include/state.inc#L182-L233).

### Proofs

The `equal` claim covers the application visibility rule and all baseline guarantees
through the checked Stream and Slot calls. The `placement_equal` claim covers
both linked call displacements for every permitted placement.

- [Libp2p.AppStream.ARM64.equal and placement_equal](../../lean/Requirements/AppStreamARM64Equal.lean) cover Linux, macOS and Windows.
- [Libp2p.AppStream.X86_64.equal and placement_equal](../../lean/Requirements/AppStreamX86_64Equal.lean) cover Linux, macOS and Windows.
- [Libp2p.AppStream.RISCV64.equal and placement_equal](../../lean/Requirements/AppStreamRISCV64Equal.lean) cover Linux.

## Function `libp2p_on_stream_write`

Queues application bytes on a reported stream.

### Signature

```
libp2p_on_stream_write(state, event, actions) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Initialized node state with stream table and heap |
| `event` | input | [StreamWriteEvent](#type-streamwriteevent) with handle at byte 16, byte count at 24 and payload at 32 |
| `actions` | input/output | Action buffer with extent, record offset and used byte count |

### Returns

- Status 0 on every path. An ignored event or a stream reset also consumes the event.

### Caller must

- Pass separate eight-byte aligned buffers with nonwrapping extents. Keep the event and its payload readable and stable. Grant exclusive access to the state and actions and keep code and return storage separate.
- Establish the [stream geometry](../../lean/Reference/Stream.lean) and the [queue and action invariants](../../lean/Requirements/OnStreamWrite.lean). The pending byte count plus the requested length must fit in 64 bits for an active stream.

### Function does

- Calls [app_stream](#function-libp2p_app_stream) to check the index, generation, live header, application kind and reported bit. Ignores a failed lookup or a stream with the local FIN or reset bit set.
- Calls [stream_queue](#function-libp2p_stream_queue) with a private request when the total fits the limit at state byte 720. An empty write adds no node.
- Calls [stream_abort](#function-libp2p_stream_abort) with the checked event handle and reason LIMIT (4) on overflow or allocation failure. This releases the queued data even when there is no space for a reset action.

### Function never

- Modifies the input event or makes an OS call.

### Effects and limits

- The queue, allocator and stream fields may change. A reset appends a 24-byte action if there is room.
- The function uses 80 bytes of its own stack on each ISA, including the incoming return address on x86-64. The [model](../models/on-stream-write.md) gives the instruction bound including nested calls.

### ABI

- Role: L0.
- Local symbol `libp2p_on_stream_write` follows the core ABI in Section 6. Its three buffer pointers are `state`, `event` and `actions` in that order.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/on-stream-write.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.OnStreamWrite.ARM64.equal`](../../lean/Proofs/OnStreamWriteARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnStreamWriteARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnStreamWrite.X86_64.equal`](../../lean/Proofs/OnStreamWriteX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnStreamWriteX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnStreamWrite.RISCV64.equal`](../../lean/Proofs/OnStreamWriteRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnStreamWriteRISCV64Equal.lean) | Linux |

## Function `libp2p_on_stream_close`

Requests a graceful close of the application side of a reported stream.

### Signature

```
libp2p_on_stream_close(state, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Initialized node state with a stream table |
| `event` | input | [StreamCloseEvent](#type-streamcloseevent) with a handle at byte 16 |

### Returns

- Status 0, including for an absent or stale handle.

### Caller must

- Provide separate, eight-byte aligned buffers with nonwrapping extents. Keep the first 24 event bytes readable and stable. Hold exclusive access to the state and separate both buffers from code and return storage.
- Establish the [stream table invariant](../../lean/Reference/Stream.lean). The aligned offset at byte 1312 is at least 2008. The count at byte 1320 is between 1 and 1,048,576 inclusive. Each 368-byte slot fits in the state.

### Function does

- Checks the index, generation, live flag, application kind and `SF_REPORTED` bit. If they match, sets `SF_FIN` in the stream flags. Repeating the request has the same effect.
- Leaves the state unchanged on any failed check.

### Function never

- Discards queued data, calls another function or performs I/O.

### Effects

- Only the selected flags word at slot offset 24 may be written. The drain path sends FIN for yamux or Close for mplex after the queue empties.
- Buffer addresses, table geometry, handle, slot header, kind and reported bit are public. The other flags and queued bytes do not affect the branch or address trace.

### Limits

- At most 24 instructions on ARM64, 21 on x86-64 and 27 on RISC-V.
- The return address uses eight stack bytes on x86-64. ARM64 and RISC-V use no stack space.

### ABI

- Role: L0.
- Local symbol `libp2p_on_stream_close` uses the Section 6 core ABI. Argument order is `state`, `event`.

### Reference

- The [Lean reference](../../lean/Reference/OnStreamClose.lean) uses [application visibility](../../lean/Reference/AppStream.lean), the [pinned close requirement](https://github.com/bitminetech/asm-libp2p/blob/51047ff35d69f79b3256f9a56871abcb94d7f781/docs/reference/streams.md#function-libp2p_on_stream_close) and the [state layout](https://github.com/bitminetech/asm-libp2p/blob/51047ff35d69f79b3256f9a56871abcb94d7f781/include/state.inc).

### Proofs

- `equal` covers the state update, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/on-stream-close.md).
- The [reference cases](../../verification/on-stream-close/ReferenceVectors.lean) and [direct vectors](../../verification/on-stream-close/vectors.c) check 10,757 cases including stale, absent, hidden and already closing streams.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.OnStreamClose.ARM64.equal`](../../lean/Proofs/OnStreamCloseARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnStreamCloseARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnStreamClose.X86_64.equal`](../../lean/Proofs/OnStreamCloseX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnStreamCloseX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnStreamClose.RISCV64.equal`](../../lean/Proofs/OnStreamCloseRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnStreamCloseRISCV64Equal.lean) | Linux |

## Function `libp2p_on_stream_reset`

Resets a stream for the application.

### Signature

```
libp2p_on_stream_reset(state, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Initialized [node state](node.md#type-state) |
| `event` | input | [StreamResetEvent](#type-streamresetevent) with a handle at byte 16 |

### Returns

- Returns zero, including when the handle is stale or invisible.

### Caller must

- Provide nonoverlapping eight-byte aligned buffers with nonwrapping extents, disjoint from code and private stack storage. Keep the first 24 event bytes readable and stable. Hold exclusive access to the state.
- Supply a valid stream table at an aligned offset of at least 2008 from the state base. The table offset and count are at bytes 1312 and 1320. All 1 to 1,048,576 slots must fit.
- For a visible application handle, satisfy the queue and allocator invariants of [stream reset](#function-libp2p_stream_reset).

### Function does

- Checks bounds, generation, liveness, application kind and the reported bit. A failed test leaves state unchanged.
- On success, passes the stream offset in a private word to `libp2p_stream_reset`. This releases the queued chunks, empties the queue, sets `SF_RST` and clears `SF_REPORTED`. A repeated request then finds no visible stream.

### Function never

- Emits a STREAM_RESET action, makes an OS call or retains the event pointer.

### Effects

- Successful requests end visibility and transfer queued storage back to the allocator. The next drain sends a transport reset and frees the slot.

### Limits

- For N queued chunks, at most 41 + 942N instructions on x86-64, 48 + 942N on ARM64 and 51 + 942N on RISC-V, including callees.
- Private stack below the entry stack pointer, including nested calls, is 48 bytes on x86-64, 80 bytes on ARM64 and 48 bytes on RISC-V.

### ABI

- Role: L0.
- The local symbol `libp2p_on_stream_reset` uses the Section 6 core ABI. Argument order is `state`, `event`.

### Reference

- The [Lean reference](../../lean/Reference/OnStreamReset.lean) combines application handle lookup with queue reset under the [pinned event requirements](https://github.com/bitminetech/asm-libp2p/blob/91b128844ab75e5c420015dd43e5e95aefdc3fe8/docs/reference/streams.md#function-libp2p_on_stream_reset) and [state layout](https://github.com/bitminetech/asm-libp2p/blob/91b128844ab75e5c420015dd43e5e95aefdc3fe8/include/state.inc).

### Proofs

- `equal` covers the reference result, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/on-stream-reset.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.OnStreamReset.ARM64.equal`](../../lean/Proofs/OnStreamResetARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnStreamResetARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnStreamReset.X86_64.equal`](../../lean/Proofs/OnStreamResetX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnStreamResetX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnStreamReset.RISCV64.equal`](../../lean/Proofs/OnStreamResetRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnStreamResetRISCV64Equal.lean) | Linux |

## Function `libp2p_stream_append`

Appends a prepared send chunk to a live stream's queue.

### Signature

```
libp2p_stream_append(state, input) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Aligned portable library state containing the stream slot and its heap blocks |
| `input` | input | Two aligned little-endian u64 offsets from the state start, the stream slot at byte 0 and the incoming chunk payload at byte 8 |

### Returns

- `0` after the queue owns the chunk.

### Caller must

- Provide the complete, nonwrapping state and a readable 16-byte input buffer. Both start at addresses divisible by 8 and occupy disjoint regions.
- Supply a live 368-byte stream slot and a distinct, occupied heap block for the incoming chunk, with its full header and payload inside the state.
- Supply a detached chunk with `next = NONE`, `done = 0`, and length within its block capacity.
- Own the stream, queue and incoming chunk exclusively for the call. The existing queue is a finite ordered chain of distinct occupied heap blocks. Each member's `done` is at most its length.
- Set head and tail to `NONE` for an empty queue. Otherwise they identify the first and last members, and the last member's next offset is `NONE`.
- Set the byte count to the sum of the members' unsent bytes. The sum after appending fits in u64.

### Function does

- Set the head to the incoming offset for an empty queue. Otherwise set the previous tail's next field to the incoming offset.
- Set the tail to the incoming offset and add the incoming length to the queued byte count.
- Preserve existing membership order and transfer the incoming chunk to the same stream as the last member.

### Function never

- Allocates, frees, copies payload data, or calls the OS.
- Modifies the input, the incoming chunk, or state bytes outside the selected link, tail and byte-count words.

### Limits

- The assembly handles either empty or nonempty queues in a fixed number of steps with no queue traversal.
- Its stack footprint is the 8-byte return word on x86-64 and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_stream_append`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `input`.

### Requirements source

- [Pinned state, stream and heap field layout](https://github.com/bitminetech/asm-libp2p/blob/b87402288ebcf808e6df3568079d453a60935f40/include/state.inc)
- [Pinned preparation and owner transfer in the Identify caller](https://github.com/bitminetech/asm-libp2p/blob/b87402288ebcf808e6df3568079d453a60935f40/asm/core/arm64/stream.s)
- [Pinned definition of the unsent byte count](https://github.com/bitminetech/asm-libp2p/blob/b87402288ebcf808e6df3568079d453a60935f40/asm/core/arm64/mux.s)

## Type `Stream`

One stream of yamux, mplex or QUIC: its ID, negotiation, windows and queue.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `gen` | u32 | Generation of the slot |
| 4 | `used` | u32 | 1 while the slot is in use |
| 8 | `conn` | u64 | Index of its connection |
| 16 | `id` | u64 | The muxer stream ID; on QUIC, the asm-quic stream handle, or 0 before STREAM_OPENED |
| 24 | `flags` | u64 | SF_ flags of include/state.inc |
| 32 | `kind` | u64 | SK_NEGOTIATING, SK_GOSSIP_IN, SK_GOSSIP_OUT, SK_APP or SK_IDENTIFY |
| 40 | `proto` | u64 | App protocol index, or the proposal accepted |
| 48 | `tag` | u64 | The tag of OPEN_STREAM |
| 56 | `peer` | u64 | Index of the peer of its connection |
| 64 | `send_win` | u64 | Yamux send window |
| 72 | `recv_win` | u64 | Yamux receive window |
| 80 | `recv_pend` | u64 | Bytes taken, not yet granted back |
| 88 | `q_head` | u64 | Heap offset of the first queued chunk, or NONE |
| 96 | `q_tail` | u64 | Heap offset of the last queued chunk, or NONE |
| 104 | `q_bytes` | u64 | Bytes queued, not yet sent |
| 112 | `next` | u64 | Index of the next stream of the connection, or NONE |
| 120 | `prev` | u64 | Index of the previous stream, or NONE |
| 128 | `ms_state` | u64 | Negotiation record: state |
| 136 | `ms_len` | u64 | Bytes of the multistream message held |
| 144 | `ms_need` | u64 | Bytes of its varint length |
| 152 | `ms_buf` | 136 bytes | The multistream message being read |
| 288 | `proposals` | u64 | Heap offset of the proposals (outbound app streams) |
| 296 | `prop_count` | u64 | Proposals |
| 304 | `prop_index` | u64 | The proposal now on offer |
| 312 | `rpc_buf` | u64 | Gossipsub RPC being read: heap offset |
| 320 | `rpc_len` | u64 | Its length |
| 328 | `rpc_got` | u64 | Bytes of the RPC read so far |
| 336 | `rpc_varint` | u64 | The length prefix being read |
| 344 | `rpc_shift` | u64 | Bits of the length prefix read |
| 352 | `target` | u64 | The kind it becomes once negotiated |
| 360 | `qflight` | u64 | QUIC: bytes written to asm-quic and not yet acknowledged, at most `quic_window` |

### Rules

- A stream lives on one connection, and is freed when it is dead after the drain, or when the connection ends.


## Type `OpenStreamEvent`

The application opens a stream to a peer.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `peer` | u64: a handle ([`Handle`](node.md#type-handle)) | The peer |
| 24 | `tag` | u64 | Any value: STREAM_OPENED or STREAM_FAILED carries it back |
| 32 | `count` | u64 | Proposals, 1 to `LIBP2P_MAX_PROPOSALS` |
| 40 | `protocols` | `count` [`ProtocolEntry`](node.md#type-protocolentry) | The protocols, in order of preference |

### Rules

- Kind `LIBP2P_EVENT_OPEN_STREAM`; the size covers the proposals.
- It ends in STREAM_OPENED or STREAM_FAILED, with the tag.


## Type `StreamWriteEvent`

The application writes bytes to a stream.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `stream` | u64: a handle ([`Handle`](node.md#type-handle)) | The stream |
| 24 | `count` | u64 | Bytes |
| 32 | `data` | `count` bytes | The bytes |

### Rules

- Kind `LIBP2P_EVENT_STREAM_WRITE`; the size covers the bytes.
- Bytes go out in order, after the bytes written before.


## Type `StreamCloseEvent`

The application closes its side of a stream.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `stream` | u64: a handle ([`Handle`](node.md#type-handle)) | The stream |

### Rules

- Kind `LIBP2P_EVENT_STREAM_CLOSE`, size at least `LIBP2P_EV_STREAM_SIZE`.
- Bytes queued before it still go out; then FIN or Close.
- A stale handle does nothing.


## Type `StreamResetEvent`

The application resets a stream.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `stream` | u64: a handle ([`Handle`](node.md#type-handle)) | The stream |

### Rules

- Kind `LIBP2P_EVENT_STREAM_RESET`, size at least `LIBP2P_EV_STREAM_SIZE`.
- Queued bytes are dropped; no action follows.
- A stale handle does nothing.


## Type `StreamInboundAction`

The peer opened a stream for a protocol of the config.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `stream` | u64: a handle ([`Handle`](node.md#type-handle)) | The stream |
| 24 | `peer` | u64: a handle ([`Handle`](node.md#type-handle)) | The peer |
| 32 | `protocol` | u64 | Index in the protocol list of the config |

### Rules

- Kind `LIBP2P_ACTION_STREAM_INBOUND`, size `LIBP2P_ACT_SI_SIZE`.
- STREAM_DATA of the stream comes after it.


## Type `StreamOpenedAction`

A stream of OPEN_STREAM is ready.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `stream` | u64: a handle ([`Handle`](node.md#type-handle)) | The stream |
| 24 | `tag` | u64 | The tag of OPEN_STREAM |
| 32 | `index` | u64 | The proposal the peer took |

### Rules

- Kind `LIBP2P_ACTION_STREAM_OPENED`, size `LIBP2P_ACT_SO_SIZE`.
- Once for each stream.


## Type `StreamFailedAction`

A stream of OPEN_STREAM did not open.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `tag` | u64 | The tag of OPEN_STREAM |
| 24 | `reason` | u64 | `LIBP2P_REASON_<NAME>` |

### Rules

- Kind `LIBP2P_ACTION_STREAM_FAILED`, size `LIBP2P_ACT_FAILED_SIZE`.
- Once for each stream that does not open.


## Type `StreamDataAction`

Bytes the peer sent on a stream.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `stream` | u64: a handle ([`Handle`](node.md#type-handle)) | The stream |
| 24 | `count` | u64 | Bytes |
| 32 | `data` | `count` bytes | The bytes |

### Rules

- Kind `LIBP2P_ACTION_STREAM_DATA`; the size covers the bytes.
- Bytes come in order.


## Type `StreamEofAction`

The peer closed its side of a stream.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `stream` | u64: a handle ([`Handle`](node.md#type-handle)) | The stream |

### Rules

- Kind `LIBP2P_ACTION_STREAM_EOF`, size `LIBP2P_ACT_STREAM_SIZE`.
- No STREAM_DATA of the stream follows.


## Type `StreamResetAction`

A stream ended abnormally.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `stream` | u64: a handle ([`Handle`](node.md#type-handle)) | The stream |

### Rules

- Kind `LIBP2P_ACTION_STREAM_RESET`, size `LIBP2P_ACT_STREAM_SIZE`.
- The peer reset it, this side reset it, or its connection ended while it was open one way: bytes may be lost. The handle stops working.


## Test vectors

- Scenarios of [tests/runner/runner.c](../../tests/runner/runner.c): yamux, mplex, fallback, mplex_first, streams_yamux, streams_mplex, errors, limits.
- The shell loop test ([tests/shell/loop.c](../../tests/shell/loop.c)): an echo of 256 KiB over yamux and mplex.
- transport-interop of libp2p/test-plans ([tests/interop/](../../tests/interop/)): ping streams with 16 implementations.

## Results

<!-- CI generates the tick table for each function here. -->

### `libp2p_stream_index`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_stream_at`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_stream_conn`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_stream_handle`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_stream_new`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_free`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_kill`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_failed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_queue`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_ms_out`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_ms_proto`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_open`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gs_proposal`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_stream_propose`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_is_proposal`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_find_proto`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_data`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_abort`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_reset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_ms`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_remote_fin`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_open_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_app_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_stream_write`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_stream_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_stream_reset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream_append`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
