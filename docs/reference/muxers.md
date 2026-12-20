# Muxers

yamux and mplex streams on a connection.

## Contents

### Functions

- [`libp2p_mux_feed`](#function-libp2p_mux_feed): hands plaintext to the muxer.
- [`libp2p_mux_data`](#function-libp2p_mux_data): hands frame data to its stream.
- [`libp2p_mux_end_frame`](#function-libp2p_mux_end_frame): acts on the flags of a frame.
- [`libp2p_mux_find`](#function-libp2p_mux_find): finds a stream by muxer ID.
- [`libp2p_mux_rst`](#function-libp2p_mux_rst): queues a reset for a stream without a slot.
- [`libp2p_mux_error`](#function-libp2p_mux_error): closes a connection that broke the muxer protocol.
- [`libp2p_yamux_feed`](#function-libp2p_yamux_feed): reads yamux frames.
- [`libp2p_yamux_frame`](#function-libp2p_yamux_frame): handles one yamux header.
- [`libp2p_yamux_stream`](#function-libp2p_yamux_stream): finds or opens the stream of a yamux frame.
- [`libp2p_mplex_feed`](#function-libp2p_mplex_feed): reads mplex messages.
- [`libp2p_mplex_frame`](#function-libp2p_mplex_frame): handles one mplex header.
- [`libp2p_yamux_header`](#function-libp2p_yamux_header): writes a yamux header.
- [`libp2p_mplex_header`](#function-libp2p_mplex_header): writes an mplex header.
- [`libp2p_chunk_take`](#function-libp2p_chunk_take): takes bytes from the queue of a stream.
- [`libp2p_yamux_emit`](#function-libp2p_yamux_emit): writes the yamux frames of a stream.
- [`libp2p_mplex_emit`](#function-libp2p_mplex_emit): writes the mplex messages of a stream.
- [`libp2p_mux_gather`](#function-libp2p_mux_gather): writes the muxer frames of a connection.
- [`libp2p_drain`](#function-libp2p_drain): turns queued bytes into SEND actions.
- [`libp2p_drain_conn`](#function-libp2p_drain_conn): writes one SEND action for a connection.
- [`libp2p_out_drop`](#function-libp2p_out_drop): drops bytes from the output buffer.
- [`libp2p_conn_pending`](#function-libp2p_conn_pending): tells whether a connection has frames to send.

### Types

- [`Chunk`](#type-chunk): queued bytes of a stream.
- [`SendAction`](#type-sendaction): bytes for the shell to write.

### Constants

- `LIBP2P_YAMUX_WINDOW`: the first window of a yamux stream.
- `LIBP2P_YAMUX_BACKLOG`: inbound yamux streams that may wait for ACK.
- `LIBP2P_MPLEX_MAX`: bytes of an mplex message.
- `LIBP2P_NOISE_PLAIN`: plaintext bytes of a Noise transport message.

## Spec

- Document: [yamux/README.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/yamux/README.md) and [mplex/README.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/mplex/README.md), libp2p/specs at commit c750236.
- Section: yamux framing, flags and flow control; mplex messages and flags.

## Function `libp2p_mux_feed`

Hands plaintext bytes to the muxer of a connection.

### Signature

```
libp2p_mux_feed(conn, p, n) -> taken
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | [`Connection`](connections.md#type-connection) slot |
| `p` | input | n bytes |
| `n` | input | u64 |

### Function does

- Calls `libp2p_yamux_feed` or `libp2p_mplex_feed`, as the connection chose.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_mux_feed`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V). It returns the bytes taken, not a status.
- Argument order: `conn`, `p`, `n`.

## Function `libp2p_mux_data`

Hands data bytes of the current frame to its stream.

### Signature

```
libp2p_mux_data(conn, p, n) -> taken
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | [`Connection`](connections.md#type-connection) slot |
| `p` | input | n bytes |
| `n` | input | u64 |

### Function does

- Takes at most the bytes left in the frame.
- yamux: takes them off the receive window and counts them for the next window update.
- Passes them to the stream with `libp2p_stream_data`; drops them when the frame has no stream.
- Runs `libp2p_mux_end_frame` when the frame ends.

### Function never

- Makes an OS call.

### Limits

- Uses 288 bytes of stack on x86-64 including the return address, 288 bytes on ARM64 and 304 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_mux_data`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V). It returns the bytes taken, not a status.
- Argument order: `conn`, `p`, `n`.

## Function `libp2p_mux_end_frame`

Detach the completed frame and handle its peer reset or end of stream.

### Signature

```
libp2p_mux_end_frame(state, request, actions) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | Node state containing the connection, stream table, peers and heap |
| `request` | Input | 192-byte snapshot described below |
| `actions` | State | Application action list |

### Returns

Returns zero after consuming the frame, including when a notification cannot fit.

### Caller must

- Supply disjoint eight-byte aligned buffers and exclusive access to the node and action list.
- Put the connection's state-relative byte offset at 176. Put zero at 184 for a missing stream, or the zero-extended u32 used field of the selected row. A present index must be in range and a live row must belong to this connection.
- For RST on a live row, supply the [stream termination descriptor](streams.md#function-libp2p_stream_kill) in the first 176 bytes. Use reason `LIBP2P_REASON_CLOSED` and set the descriptor's current stream at 128 to `NONE`, as observed after detachment.
- For FIN without RST on a live row, supply the row byte offset at zero and the generation-qualified stream handle at 160. Meet the [remote FIN requirements](streams.md#function-libp2p_stream_remote_fin) for the stream and action list.

### Function does

- Clears the connection's current stream, including when the stream is missing or inactive.
- On a live row with RST, calls `libp2p_stream_kill`. RST takes precedence over FIN.
- On a live row with FIN alone, calls `libp2p_stream_remote_fin`. If its required EOF notification does not fit, the stream flags and action list stay unchanged.

### Function never

- Changes the request, delivers two notifications for one frame or calls the OS.

### Effects

- May release a stream and its allocations or update its flags. The caller publishes any appended action.

### Limits

- Uses a 16-byte frame per ISA including the x86-64 return address. Release work depends on the queue length.

### ABI

- Role: L0.
- Symbol: `libp2p_mux_end_frame`, local to its object.
- Uses the section 6 core ABI with pointers in signature order.

### Reference

- The [reference](../../lean/Reference/MuxEndFrame.lean) composes detachment, termination and remote FIN. The [requirements](../../lean/Requirements/MuxEndFrame.lean) connect the snapshot to the selected stream and require reset priority.

### Proofs

- `equal` covers the transition, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/mux-end-frame.md).
- [Reference vectors](../../verification/mux-end-frame/ReferenceVectors.lean) and [direct vectors](../../verification/mux-end-frame/vectors.c) cover 15,360 cases.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.MuxEndFrame.ARM64.equal`](../../lean/Proofs/MuxEndFrameARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MuxEndFrameARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.MuxEndFrame.X86_64.equal`](../../lean/Proofs/MuxEndFrameX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MuxEndFrameX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.MuxEndFrame.RISCV64.equal`](../../lean/Proofs/MuxEndFrameRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MuxEndFrameRISCV64Equal.lean) | Linux |

## Function `libp2p_mux_find`

Finds the first stream with the requested muxer ID and opening side.

### Signature

```
libp2p_mux_find(state, query, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Initialized node state with a stream table of 368-byte slots |
| `query` | input | Three little-endian u64 words giving the head index, stream ID and opening side |
| `result` | output | One little-endian u64 offset from the state base |

### Returns

- Status 0, including when no stream matches.

### Caller must

- Supply eight-byte aligned buffers with nonwrapping extents. Keep the inputs stable and the result exclusively writable and disjoint from them, the code and return storage.
- Provide a valid [stream table](../../lean/Reference/Stream.lean) with its offset and count at bytes 1312 and 1320 of state.
- Copy the connection's `C_STREAM_HEAD` into the first query word. Each reachable index must be in range and occur once. The final `S_NEXT` must be `NONE`. The empty chain starts with `NONE`.
- Supply side 1 for a locally opened stream or 0 for a remotely opened stream.

### Function does

- Follows the chain in order. Tests `S_ID` and the `SF_LOCAL` bit in `S_FLAGS`.
- Writes the first matching slot's byte offset or zero if the chain has no match.

### Function never

- Follows a link after a match, changes the input buffers, calls another function or performs I/O.

### Effects

- Writes all eight result bytes. The caller converts a nonzero offset to a slot address.
- The addresses, table offset, chain indices, IDs and opening sides are public. Other flag bits do not affect the control path or memory addresses.

### Limits

- For a chain of `n` entries, at most `13n + 12` instructions on ARM64, `13n + 10` on x86-64 and `11n + 11` on RISC-V.
- Stack use is eight bytes for the return address on x86-64 and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_mux_find` uses the Section 6 core ABI. Argument order is `state`, `query`, `result`.

### Reference

- The [Lean lookup](../../lean/Reference/MuxFind.lean) follows the [pinned muxer requirements](https://github.com/bitminetech/asm-libp2p/blob/b0a0f794c152e5a679c59577ba90e61c026260e7/docs/reference/muxers.md#function-libp2p_mux_find) and [state layout](https://github.com/bitminetech/asm-libp2p/blob/b0a0f794c152e5a679c59577ba90e61c026260e7/include/state.inc).

### Proofs

- `equal` covers the lookup, result, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/mux-find.md).
- The [reference cases](../../verification/mux-find/ReferenceVectors.lean) and [direct vectors](../../verification/mux-find/vectors.c) cover 11,856 combinations of chain lengths, slot permutations, IDs, sides and first matches.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.MuxFind.ARM64.equal`](../../lean/Proofs/MuxFindARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MuxFindARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.MuxFind.X86_64.equal`](../../lean/Proofs/MuxFindX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MuxFindX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.MuxFind.RISCV64.equal`](../../lean/Proofs/MuxFindRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MuxFindRISCV64Equal.lean) | Linux |

## Function `libp2p_mux_rst`

Queues a reset for a stream that has no slot.

### Signature

```
libp2p_mux_rst(queue, reset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `queue` | state | 32 bytes at offset 1632 of an exclusively borrowed [connection slot](connections.md#type-connection), aligned to 8 bytes. A little-endian u64 count precedes six little-endian u32 reset words. |
| `reset` | input | An initialized 8-byte, 8-aligned buffer disjoint from the queue. Its first four bytes are a little-endian yamux stream ID or mplex reset header. The remaining four bytes are padding. |

### Caller must

- Supply an initialized queue and reset buffer with the stated sizes and alignment. Keep both ranges disjoint from code and the return address.
- Grant exclusive write access to the queue. Keep the reset buffer readable and unchanged until return.
- Provide the [core entry conditions](../models/mux-rst.md) for the target, including a valid return address and aligned stack.

### Returns

- Status 0 for both a successful append and a full queue.

### Function does

- Appends the reset word at the current count and increments the count when the unsigned count is below six.
- Leaves the queue unchanged when the unsigned count is six or more. Neighboring state and other entries are preserved in both cases.
- Returns status 0 in both cases. The next drain sends queued resets.
- Uses the public count and buffer addresses to select its execution path and memory addresses. The reset word does not affect the architectural address or control trace.
- The yamux and mplex callers initialize the input in their aligned stack frames. Yamux provides the original stream ID and mplex provides the encoded reset header.

### Function never

- Makes an OS call.
- Writes outside the count and the one available slot, or modifies the reset buffer.

### Effects

- A successful append updates one four-byte slot and the eight-byte count. The full path writes nothing.

### Limits

- Stack of its own is 8 bytes on x86-64 for the return address and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_mux_rst`, local to its object.
- Convention: the core ABI for each ISA in ARCHITECTURE.md section 6.
- Argument order: `queue`, `reset`.

### Reference

The [queue reference](../../lean/Reference/MuxRst.lean) follows the pinned connection layout and reset handling in the [model notes](../models/mux-rst.md).

### Proofs

For ordinary user memory, `equal` proves the append and full paths, status, ABI preservation, memory bounds, termination, interference guarantees, public trace, disclosure, timing and effects. The statements cover Linux on all three ISAs and Windows and macOS on ARM64 and x86-64.

| Registered theorem | Expected statement |
|---|---|
| `Libp2p.MuxRst.ARM64.equal` | [`Equal requirements`](../../lean/Requirements/MuxRstARM64Equal.lean) |
| `Libp2p.MuxRst.X86_64.equal` | [`Equal requirements`](../../lean/Requirements/MuxRstX86_64Equal.lean) |
| `Libp2p.MuxRst.RISCV64.equal` | [`Equal requirements`](../../lean/Requirements/MuxRstRISCV64Equal.lean) |

## Function `libp2p_mux_error`

Closes a connection whose peer broke the muxer protocol.

### Signature

```
libp2p_mux_error(state, selection, actions, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Writable node state containing the connection table |
| `selection` | input | One little-endian u64 offset from state to the selected connection |
| `actions` | state | Writable action list with its header |
| `now` | input | One little-endian u64 time |

### Returns

- Returns status zero, including when the connection is already closing.

### Caller must

- Provide four disjoint, eight-byte-aligned buffers with valid extents and no address wraparound. Keep selection and time stable. Grant exclusive access to state, actions and private stack space.
- Supply a complete initialized connection slot and meet the [close requirements](connections.md#function-libp2p_conn_close) for reason CLOSED.

### Function does

- Pairs the selected offset with `LIBP2P_REASON_CLOSED` in private stack storage and calls `libp2p_conn_close`. A live connection moves to CLOSING. A full action list leaves a pending close.

### Function never

- Changes either input or makes an OS call.

### Limits

- The local frame occupies 32 bytes on ARM64 and RISC-V and 40 bytes on x86-64 plus its incoming return address. Reserve 3,200 more bytes for the nested call.
- At most 11 local instructions retire on ARM64, 10 on x86-64 and 12 on RISC-V. The close call has its own bound.

### ABI

- Role: L0.
- The local symbol follows the core ABI in ARCHITECTURE.md section 6. Pass the four buffer pointers in the declared order.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/mux-error.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.MuxError.ARM64.equal`](../../lean/Proofs/MuxErrorARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MuxErrorARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.MuxError.X86_64.equal`](../../lean/Proofs/MuxErrorX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MuxErrorX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.MuxError.RISCV64.equal`](../../lean/Proofs/MuxErrorRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MuxErrorRISCV64Equal.lean) | Linux |

## Function `libp2p_yamux_feed`

Takes frame data, or header bytes up to one whole header.

### Signature

```
libp2p_yamux_feed(conn, p, n) -> taken
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | [`Connection`](connections.md#type-connection) slot |
| `p` | input | n bytes |
| `n` | input | u64 |

### Function does

- Inside a frame: `libp2p_mux_data`.
- Else collects the 12 header bytes and handles a whole header with `libp2p_yamux_frame`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_yamux_feed`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V). It returns the bytes taken, not a status.
- Argument order: `conn`, `p`, `n`.

## Function `libp2p_yamux_frame`

Handles a 12-byte Yamux header held in the selected connection.

### Signature

```
libp2p_yamux_frame(state, request, actions, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Writable node state with connection and stream tables |
| `request` | input | One little-endian u64 holding the connection offset within state |
| `actions` | state | Writable action list with initialized header |
| `now` | input | One little-endian u64 clock reading |

### Return value

Returns zero. Protocol errors trigger the connection error transition.

### Caller must

- Supply four disjoint, eight-byte-aligned buffers with valid extents and no address wraparound. Keep the request and clock stable and give the function exclusive access to writable state, actions and private stack.
- Select an initialized [connection](connections.md#type-connection) with a finite, consistent stream chain. Meet the entry conditions for each reached lookup, allocation, reset, index, end-of-frame or error operation. The live stream fields, links, heap allocations, peer and action capacity must agree with their snapshots.

### Function does

- Reads the version, type, flags, stream ID and length in network order. The four bytes after the header do not affect the result.
- Queues a ping value for a pong when SYN is set and fewer than four values are pending.
- Closes the connection with CLOSED for GO_AWAY or an invalid version, unknown type or zero stream ID on a stream frame.
- Selects or opens a stream for Data and Window Update. A selection error or a Data length beyond the receive window closes the connection.
- Adds Window Update credit to the send window. Records the Data payload length, including for unmatched streams. A matched stream with no pending payload processes RST or FIN immediately.

### Function never

- Makes an OS call.

### Limits

- Uses 272 bytes of stack on x86-64 including the return address and 256 bytes on ARM64 and RISC-V, plus 4,096 bytes reserved for nested calls.

### ABI

- Role: L0.
- Symbol: `libp2p_yamux_frame`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `actions`, `now`.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/yamux-frame.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.YamuxFrame.ARM64.equal`](../../lean/Proofs/YamuxFrameARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/YamuxFrameARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.YamuxFrame.X86_64.equal`](../../lean/Proofs/YamuxFrameX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/YamuxFrameX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.YamuxFrame.RISCV64.equal`](../../lean/Proofs/YamuxFrameRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/YamuxFrameRISCV64Equal.lean) | Linux |

## Function `libp2p_yamux_stream`

Finds the stream of a yamux frame or opens one for SYN.

### Signature

```
libp2p_yamux_stream(state, request, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized node state with a [connection](connections.md#type-connection) and stream table |
| `request` | input | Three little-endian u64 words giving the connection offset from state, stream ID and first lookup side |
| `out` | output | One little-endian u64 word giving a stream offset from state, zero or `NONE` |

### Returns

- Status 0 on every path. The frame handler converts only a nonzero offset other than `NONE` to a slot address.

### Caller must

- Supply separate, eight-byte aligned buffers with nonwrapping extents, exclusive state and output access, stable input and private stack space.
- Pass a nonzero 32-bit stream ID. Use side 0 for SYN and side 1 otherwise.
- Maintain a valid chain of occupied slots, its head and length, valid allocator metadata, at most 256 pending acknowledgments and at most six queued resets. Meet the [entry requirements](../../lean/Requirements/YamuxStream.lean).

### Function does

- Without SYN, looks for our stream first, then the peer's. Writes zero if neither matches.
- With SYN, writes `NONE` for a duplicate peer stream or an ID of the wrong parity. A dialer receives even IDs and a listener receives odd IDs.
- For a new peer stream, writes zero and requests a reset if 256 acknowledgments are pending or allocation fails. Otherwise opens the stream and writes its offset.

### Function never

- Makes an OS call or changes the request.

### Effects

- Writes all eight output bytes. A successful open performs [stream allocation](streams.md#function-libp2p_stream_new), sets ACK and increments the pending count. A reset appends the ID only if the [reset queue](#function-libp2p_mux_rst) has room.

### Limits

- At most 1,450 instructions plus 26 per chain entry and 11 per eligible allocation slot, including callees.
- Its own frame uses 80 bytes on each ISA, including the return address on x86-64. Including nested calls, allow 168 bytes on x86-64 and 160 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_yamux_stream` uses the Section 6 core ABI. Argument order is `state`, `request`, `out`.

### Reference

- The [model notes](../models/yamux-stream.md) describe the [Lean reference](../../lean/Reference/YamuxStream.lean), public trace and linked-image checks.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/yamux-stream.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.YamuxStream.ARM64.equal`](../../lean/Proofs/YamuxStreamARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/YamuxStreamARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.YamuxStream.X86_64.equal`](../../lean/Proofs/YamuxStreamX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/YamuxStreamX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.YamuxStream.RISCV64.equal`](../../lean/Proofs/YamuxStreamRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/YamuxStreamRISCV64Equal.lean) | Linux |

## Function `libp2p_mplex_feed`

Takes message data, or header bytes one at a time.

### Signature

```
libp2p_mplex_feed(conn, p, n) -> taken
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | [`Connection`](connections.md#type-connection) slot |
| `p` | input | n bytes |
| `n` | input | u64 |

### Function does

- Inside a message: `libp2p_mux_data`.
- Else takes header bytes until both varints are whole, and handles them with `libp2p_mplex_frame`.
- Ends the connection with `libp2p_mux_error` for a bad varint or a header of 20 bytes or more.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_mplex_feed`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V). It returns the bytes taken, not a status.
- Argument order: `conn`, `p`, `n`.

## Function `libp2p_mplex_frame`

Handles one decoded mplex header and prepares the connection for its payload.

### Signature

```
libp2p_mplex_frame(state, request, actions, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Writable node state with connection and stream tables |
| `request` | input | Three little-endian u64 words holding the connection offset, encoded stream ID and flag, and payload length |
| `actions` | state | Writable action list with initialized header |
| `now` | input | One little-endian u64 clock reading |

### Return value

Returns zero. Protocol errors trigger the connection error transition.

### Caller must

- Supply four disjoint, eight-byte-aligned buffers with valid extents and no address wraparound. Keep the request and clock stable and give the function exclusive access to writable state, actions and private stack.
- Select an initialized [connection](connections.md#type-connection) with a finite, consistent stream chain. Meet the entry conditions for each reached lookup, allocation, reset, index, end-of-frame or error operation. The live stream fields, links, heap allocations, peer and action capacity must agree with their snapshots.

### Function does

- Rejects payloads above 1,048,576 bytes, IDs of 2^28 or more and flag 7 through `libp2p_mux_error`. A duplicate NewStream also triggers this error after initializing the frame.
- For NewStream, opens an incoming stream and discards its name. If allocation fails, attempts to queue a reset.
- For flags 1 through 6, looks up the ID and side. Odd flags name a locally initiated stream. Unmatched payload is discarded. A matched payload selects its stream until the payload is exhausted.
- Records FIN for Close and RST for Reset. An empty payload processes the signal immediately. An empty ordinary Message clears the stream selection.

### Function never

- Makes an OS call.

### Limits

- Uses 272 bytes of stack on x86-64 including the return address and 256 bytes on ARM64 and RISC-V, plus 4,096 bytes reserved for nested calls.

### ABI

- Role: L0.
- Symbol: `libp2p_mplex_frame`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `actions`, `now`.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/mplex-frame.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.MplexFrame.ARM64.equal`](../../lean/Proofs/MplexFrameARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MplexFrameARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.MplexFrame.X86_64.equal`](../../lean/Proofs/MplexFrameX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MplexFrameX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.MplexFrame.RISCV64.equal`](../../lean/Proofs/MplexFrameRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MplexFrameRISCV64Equal.lean) | Linux |

## Function `libp2p_yamux_header`

Writes a 12-byte yamux header.

### Signature

```
libp2p_yamux_header(type, flags, id, length) -> status
Outputs: header
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `type` | input | u64 |
| `flags` | input | u64 |
| `id` | input | u64 |
| `length` | input | u64 |
| `header` | output | fixed 12-byte buffer |

### Caller must

- Provide independently valid, 8-byte-aligned readable input buffers of
  8 bytes each, and a writable, 8-byte-aligned 12-byte output buffer. The
  output is disjoint from inputs, code and the callee's stack. Inputs may
  overlap each other. All buffers remain valid throughout the call.
- Pass input and output pointers in the ISA's core calling convention, keep
  the stack aligned, and provide a valid return address outside the helper's instruction interval. The caller and loader establish this boundary.
  The seven in-repository `YAMUX_HEADER_CALL` sites resume in their callers.
  `tests/runner/check_yamux_linked_images.py` checks the helper interval and
  all seven direct-call continuations in each final Linux, Windows, and
  native macOS runner. The loader must preserve the relative placement of
  caller and helper. Each other linked artifact or caller establishes the
  same condition for its own boundary.
- Prevent concurrent access that conflicts with the destination writes.

### Function does

- Writes version 0, the low 8 bits of `type`, the low 16 bits of `flags`,
  the low 32 bits of `id` and the low 32 bits of `length`, big endian.
  Every input word is accepted, including type bytes outside the four yamux
  frame kinds. Returns status zero.

### Function never

- Writes more than 12 bytes.
- Makes an OS call.
- Reads the previous destination contents or calls another function.

The code and buffer addresses and return address are public. The four input
words may be secret. The 12 written bytes disclose their indicated low bits.
Caller-saved registers and flags are private to the caller across this core
boundary and may retain input data. The caller is responsible for preparation,
invocation timing, the use of the result, and clearing volatile state before
an external confidentiality boundary. The timing claim covers architectural
instruction and address traces and the declared scalar timing model.

### Lean reference

The reference adapter [`Libp2p.YamuxHeader.fromWords`](../../lean/Reference/YamuxHeader.lean)
handles all input words. For the four defined frame kinds, its typed header
is the prefix of the pinned [EthLib frame encoder](https://github.com/ethereum/EthLib/blob/24f2ccdaeb9fb79a4af73c794f856c17c84a16db/EthLib/Networking/Libp2p/Yamux.lean).
### Proofs

| ID | Targets | Registered requirement |
|---|---|---|
| `equal` | ARM64 Linux, Windows, macOS | [ARM64 baseline](../../lean/Requirements/YamuxHeaderARM64Equal.lean) |
| `equal` | RISC-V Linux with Zca, without Zicfilp landing pads | [RISC-V baseline](../../lean/Requirements/YamuxHeaderRISCV64Equal.lean) |
| `equal` | x86-64 Linux, Windows, macOS | [x86-64 baseline](../../lean/Requirements/YamuxHeaderX86_64Equal.lean) |

The model assumptions, loader boundary and receipt format are recorded in
[Yamux header models](../models/yamux-header.md).

### Limits

- Retires 14 instructions on ARM64 and x86-64, and 25 on RISC-V.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_yamux_header`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Pointer order: `type`, `flags`, `id`, `length`, `header`.

## Function `libp2p_mplex_header`

Encodes the mplex header key and payload length as unsigned varints.

### Signature

```
libp2p_mplex_header(input, result) -> u64 status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `input` | input | 16 bytes containing the little-endian u64 header key at offset 0 and the little-endian u64 payload length at offset 8 |
| `result` | output | 48 bytes containing two consecutive 24-byte varint records, in key then length order |

Both pointers are 8-byte aligned. Each result record contains a little-endian u64 byte count followed by a 16-byte field holding the varint and zero padding. The caller appends the indicated prefix of each record to the wire buffer in order.

### Limits

- The two varint prefixes occupy at most 20 wire bytes.
- The wrapper reserves 24 bytes on x86-64 and 32 bytes each on ARM64 and RISC-V. On x86-64, each nested call also pushes an 8-byte return address.

### ABI

- Role: L0.
- Symbol: `libp2p_mplex_header`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `input`, `result`.
- Status is zero on return.

### Caller must

- Lend 16 readable bytes and 48 writable bytes at independent 8-byte-aligned addresses. Keep both extents live through return and keep them disjoint from each other, private stack storage, and linked code.
- Supply a valid return address outside the wrapper and writer instruction images and reserve 32 bytes of private stack below the incoming stack pointer, with the core ABI alignment. The x86-64 caller also lends its separate eight-byte return slot for reading.
- Treat both words, buffer and stack addresses, and the placement and choice of invocation as public. Publish only the returned records or their indicated wire prefixes.
- Exclude conflicting concurrent accesses to the lent bytes. Other calls may use their own disjoint memory while the helper runs.

### Function does

- Call the verified varint writer twice using input offsets 0 and 8 and output offsets 0 and 24, respectively. Write both complete records with zero padding and preserve the input.
- Return zero and restore the caller's return and stack state. Only the declared output and private stack can be written. The maximum wire prefix and stack footprints are 20 and 32 bytes, respectively.

### Function never

- Allocates, performs an OS operation, calls a callback, retains a borrowed pointer, or leaves pending accesses.
- Returns a failure status for a valid invocation or exposes previous output or private stack contents in its returned records.

### Proofs

The Section 8 proof ID is `equal` for ordinary user memory on all listed builds. The
model and trust inventory describe the linked writer identities, assumptions, kernel
checks, and limits. [Mplex header model](../models/mplex-header.md)

| ISA | OS | Registered theorem | Expected statement |
|---|---|---|---|
| ARM64 | Linux, Windows, macOS | `Libp2p.MplexHeader.ARM64.equal` | [Requirements](../../lean/Requirements/MplexHeaderARM64Equal.lean) |
| x86-64 | Linux, Windows, macOS | `Libp2p.MplexHeader.X86_64.equal` | [Requirements](../../lean/Requirements/MplexHeaderX86_64Equal.lean) |
| RISC-V 64 | Linux | `Libp2p.MplexHeader.RISCV64.equal` | [Requirements](../../lean/Requirements/MplexHeaderRISCV64Equal.lean) |

## Function `libp2p_chunk_take`

Copies a prefix of the unsent bytes of the first queued [chunk](#type-chunk).

### Signature

```
libp2p_chunk_take(state, request, destination) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Exclusive node state through the end of its heap |
| `request` | state | Four little-endian u64 words containing the head offset, byte limit, [stream](streams.md#type-stream) offset and destination shift |
| `destination` | output | Aligned transport buffer with the writable range starting at the shift |

### Returns

- Returns status 0. Replaces the byte limit with the number of bytes copied. Preserves the other request fields.

### Caller must

- Supply separate 8-byte aligned buffers and a private stack. Exclude the transport output from the state borrow. The shift is in 0 through 7 and the writable range must fit the smaller of the limit and the unsent length.
- Establish the [entry requirements](../../lean/Requirements/ChunkTake.lean). The live queue head starts 16 bytes past its allocator header. Its sent count fits its payload and the queued count covers the unsent bytes. The stream slot precedes the heap.

### Function does

- Copies the smaller of the unsent length and the limit, advances the sent count and subtracts the copied count from queued bytes.
- When no bytes remain, installs the next head, clears the tail if the queue becomes empty and [frees](../models/heap-free.md) the old head. This includes a head that is already exhausted at entry.

### Function never

- Crosses into a second chunk, reads old output bytes, retains a borrowed pointer or makes an OS call.

### Effects

- Commits the output and updated queue before return. Releases only a completed head and leaves no pending work.

### Limits

- At most 980 modeled instructions plus eight per copied byte including the allocator. Total stack use is 24 bytes on x86-64 including both return addresses, 32 on ARM64 and 16 on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_chunk_take`, local to its object.
- Convention: the section 6 core ABI with arguments `state`, `request`, `destination` in order.

### Reference

- [Chunk delivery](../../lean/Reference/ChunkTake.lean) and [model assumptions](../models/chunk-take.md).

### Proofs

- `equal` covers the byte sequence, count, queue and heap effects, ABI, memory, timing, traces and resource bounds for [x86-64](../../lean/Requirements/ChunkTakeX86_64Equal.lean), [ARM64](../../lean/Requirements/ChunkTakeARM64Equal.lean) and [RISC-V](../../lean/Requirements/ChunkTakeRISCV64Equal.lean).
- The registered theorems are [X86_64.equal](../../lean/Proofs/ChunkTakeX86_64Equal.lean), [ARM64.equal](../../lean/Proofs/ChunkTakeARM64Equal.lean) and [RISCV64.equal](../../lean/Proofs/ChunkTakeRISCV64Equal.lean) in `Libp2p.ChunkTake`.

## Function `libp2p_yamux_emit`

Writes the yamux frames a stream has to send.

### Signature

```
libp2p_yamux_emit(state, request, destination, written) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Instance storage including the connection, stream and heap |
| `request` | input | Four consecutive u64 words giving the connection byte offset from state, stream byte offset from state, skip and capacity |
| `destination` | output | skip + capacity bytes |
| `written` | output | One u64 giving the byte count, excluding skip |

### Caller must

- Provide four separate, eight-byte-aligned buffers with accessible, nonwrapping extents and keep the input stable. Give the function exclusive access to state and outputs and a separate private stack.
- Set skip to a value from 0 to 7. Use distinct live [connection](connections.md#type-connection) and [stream](streams.md#type-stream) slots before the heap. Supply valid counters, stream ID and queue links, lengths, byte totals and allocations through every removal. An ACK requires a pending acknowledgement.
- Meet the [model assumptions](../models/yamux-emit.md) for each header write and queue operation.

### Function does

- Start at destination + skip. Stop before a frame that does not fit.
- Give RST priority. Send a Window Update with RST, mark the stream dead and stop.
- Otherwise send a Window Update for SYN or ACK if requested. ACK takes priority and lowers the pending acknowledgement count. Clear both request bits.
- At 64 KiB or more of pending credit, advertise it in a Window Update, add it to the receive window and clear the pending count.
- For each Data frame use the least of the remaining head bytes, send credit and room after the 12-byte header. Require positive credit and at least 13 bytes of room. Consume the bytes, release a completed chunk and lower the send credit.
- When the queue is empty, send a requested FIN once in a Window Update. Mark the stream dead when both FINs have been exchanged.
- Store the frame byte count in written and return status 0, including when no frame fits.

### Function never

- Changes the skipped prefix or unused suffix of the destination.
- Makes an OS call.

### Limits

- The local stack uses 160 bytes on x86-64 including the return address, 160 bytes on ARM64 and 176 bytes on RISC-V. Nested calls need up to 88, 64 and 48 additional bytes respectively.

### ABI

- Role: L0.
- Symbol: `libp2p_yamux_emit`, local to its object.
- Use the section 6 core convention with buffer pointers in the order `state`, `request`, `destination`, `written` and a status result.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/yamux-emit.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.YamuxEmit.ARM64.equal`](../../lean/Proofs/YamuxEmitARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/YamuxEmitARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.YamuxEmit.X86_64.equal`](../../lean/Proofs/YamuxEmitX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/YamuxEmitX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.YamuxEmit.RISCV64.equal`](../../lean/Proofs/YamuxEmitRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/YamuxEmitRISCV64Equal.lean) | Linux |

## Function `libp2p_mplex_emit`

Writes the mplex messages a stream has to send.

### Signature

```
libp2p_mplex_emit(state, request, destination, written) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Instance storage including the connection, stream and heap |
| `request` | input | Four consecutive u64 words giving the connection byte offset from state, stream byte offset from state, skip and capacity |
| `destination` | output | skip + capacity bytes |
| `written` | output | One u64 giving the byte count, excluding skip |

### Caller must

- Provide four separate, eight-byte-aligned buffers with accessible, nonwrapping extents and keep the input stable. Give the function exclusive access to state and outputs and a separate private stack.
- Set skip to a value from 0 to 7 and capacity to at most 65,535. Supply distinct live [connection](connections.md#type-connection) and [stream](streams.md#type-stream) slots before the heap. The connection offset reserves the same request word as in yamux. Supply valid stream IDs, links, lengths, byte totals and allocations through every queue removal.
- Meet the [model assumptions](../models/mplex-emit.md) for each header write and queue operation.

### Function does

- Begin at destination + skip. Stop when the remaining capacity falls below the next message’s threshold.
- Give reset priority. With at least 16 bytes of room, send ResetInitiator or ResetReceiver, mark the stream dead and stop.
- For a pending open, require 48 bytes of room. Send NewStream with the unsigned decimal stream ID as its name and clear the open bit.
- For each queued chunk, require 17 bytes of room. Send MessageInitiator or MessageReceiver with up to the remaining capacity minus 16 bytes of payload. Write the two varints followed immediately by the payload. Consume the bytes and release any completed chunk.
- After the queue drains, send a requested close once with at least 16 bytes of room. Use CloseInitiator or CloseReceiver. Mark the stream dead when both sides have closed.
- Select the initiator variant if this side opened the stream and the receiver variant otherwise.
- Write the number of bytes appended to `written` and return status 0, including when the count is zero.

### Function never

- Changes the skipped prefix or unused suffix of the destination.
- Makes an OS call.

### Limits

- The local stack uses 208 bytes on x86-64 including the return address, 208 bytes on ARM64 and 224 bytes on RISC-V. Nested calls need up to 88, 64 and 48 additional bytes respectively.

### ABI

- Role: L0.
- The symbol `libp2p_mplex_emit` is local to its object.
- Use the section 6 core convention with buffer pointers in the order `state`, `request`, `destination`, `written` and a status result.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/mplex-emit.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.MplexEmit.ARM64.equal`](../../lean/Proofs/MplexEmitARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MplexEmitARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.MplexEmit.X86_64.equal`](../../lean/Proofs/MplexEmitX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MplexEmitX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.MplexEmit.RISCV64.equal`](../../lean/Proofs/MplexEmitRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MplexEmitRISCV64Equal.lean) | Linux |

## Function `libp2p_mux_gather`

Writes the muxer frames a connection has to send.

### Signature

```
libp2p_mux_gather(conn, dst, room) -> bytes
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | [`Connection`](connections.md#type-connection) slot |
| `dst` | output | `room` bytes |
| `room` | input | u64 |

### Function does

- First the frames of the connection: yamux pongs, then resets of streams without a slot.
- Then the frames of each stream in turn, from the stream after the last one served.
- Frees dead streams.
- Stops when fewer than 32 bytes are left, and keeps its place for the next time.

### Function never

- Makes an OS call.

### Limits

- The frame occupies 336 bytes on x86-64 including the return address, 336 bytes on ARM64 and 352 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_mux_gather`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V). It returns the bytes written, not a status.
- Argument order: `conn`, `dst`, `room`.

## Function `libp2p_drain`

Turns what connections have to send into SEND actions.

### Signature

```
libp2p_drain()
```

### Function does

- Gives the CLOSE that a full action list held back.
- For each live connection, writes SEND actions with `libp2p_drain_conn` while it sends.
- Asks for a wakeup now when the action list fills.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_drain`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).

## Function `libp2p_drain_conn`

Writes one SEND action for a connection.

### Signature

```
libp2p_drain_conn(conn) -> 0, 1 or 2
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | [`Connection`](connections.md#type-connection) slot |

### Function does

- Sends at most the send window left (`send_window` less the bytes with the shell), 256 KiB, and the room of the action list.
- Bytes before the transport keys go first as they are.
- Then Noise transport messages: bytes before the muxer, then muxer frames, each message at most `LIBP2P_NOISE_PLAIN` bytes.
- Gives 1 when it wrote one SEND, 0 when there is nothing to send or less than 4096 bytes of window, and 2 when the action list has less than 4096 bytes of room.

### Function never

- Makes an OS call.

### Effects

- The bytes count as with the shell until SENT events count them out.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_drain_conn`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V). It returns 0, 1 or 2, not a status.
- Argument order: `conn`.

## Function `libp2p_out_drop`

Removes a prefix from a connection's bounded output buffer.

### Signature

```
libp2p_out_drop(count, output) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `count` | input | Aligned little-endian u64 prefix length |
| `output` | state | Aligned little-endian u64 length followed by 768 bytes of capacity at `C_OUT_LEN` in the [connection](connections.md#type-connection) |

### Caller must

- Pass pointers to separate, aligned buffers. Keep the eight-byte count stable and give the function exclusive access to the 776-byte output.
- Keep both buffers disjoint from code and the active stack. Supply the stack space and ordinary RAM described in the [model](../models/out-drop.md).

### Function does

- Return 0 when the output length is at most 768 and the count fits that length.
- Move the retained suffix forward with `libp2p_copy`, then publish its length.
- Return 1 for an invalid length or excessive count and preserve the entire output.

### Function never

- Modify the count or clear bytes beyond the new length.
- Make an OS call.

### Effects

- On success the only output writes are the length word and the retained prefix of the payload. Dropping the entire output writes a zero length.

### Limits

- Allow 96 stack bytes on ARM64 and 80 on RISC-V.
- Allow 80 bytes below the entry stack pointer and the eight-byte caller return address on x86-64, including the nested call.

### ABI

- Role: L0.
- The object-local symbol is `libp2p_out_drop`.
- The core ABI takes `count` followed by `output` and returns a word status.

### Reference

- The [output reference](../../lean/Reference/OutDrop.lean) implements the [pinned output rule](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/muxers.md#function-libp2p_out_drop). The status covers out-of-range arguments.

### Proofs

- `equal` covers the reference transition and shared baseline for [x86-64](../../lean/Requirements/OutDropX86_64Equal.lean), [ARM64](../../lean/Requirements/OutDropARM64Equal.lean) and [RISC-V](../../lean/Requirements/OutDropRISCV64Equal.lean).

## Function `libp2p_conn_pending`

Reports whether an open connection has muxer work ready for the drain loop.

### Signature

```
libp2p_conn_pending(state, conn, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Initialized node state with a stream table of 368-byte slots |
| `conn` | input | [Connection](connections.md#type-connection) slot, readable through byte 1639 |
| `result` | output | One little-endian u64 readiness bit |

### Returns

- Status 0, including when the connection has no pending work.

### Caller must

- Provide eight-byte aligned buffers with independently established nonwrapping extents. Keep both inputs stable. The connection may be a slot in the state.
- Provide a valid [stream table](../../lean/Reference/Stream.lean) with its offset and count at bytes 1312 and 1320 of state. From `C_STREAM_HEAD`, every reachable index must be in range and occur once. The last `S_NEXT` is `NONE`. An empty chain starts with `NONE`.
- Keep the eight result bytes exclusively writable and disjoint from both inputs, code and return storage.

### Function does

- Writes 1 if a pong or reset is pending, or a stream has SYN, ACK or RST pending, needs a FIN, is dead or has at least 65,536 bytes of receive credit to return.
- Also writes 1 for queued data if the connection uses mplex or the yamux send window is nonzero. Otherwise writes 0.

### Function never

- Changes either input, follows another link after finding work, calls another function or performs I/O.

### Effects

- Overwrites the full result word. The drain loop uses it to decide whether to continue.
- Public inputs include buffer addresses, table offset, chain indices, pending control counts, muxer selection, the tested control and FIN bits, receive credit above the low 16 bits, queue heads and send windows. Unrelated fields and payload bytes do not affect the branch or address trace.

### Limits

- For a chain of `n` entries, at most `23n + 17` instructions on ARM64, `25n + 15` on x86-64 and `21n + 15` on RISC-V.
- Stack use is eight bytes for the return address on x86-64 and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_conn_pending` uses the Section 6 core ABI. Argument order is `state`, `conn`, `result`.

### Reference

- The [Lean reference](../../lean/Reference/ConnPending.lean) follows the [pinned readiness rules](https://github.com/bitminetech/asm-libp2p/blob/74c59e837cdd949584616db2f6f4742cbd486778/docs/reference/muxers.md#function-libp2p_conn_pending) and [state layout](https://github.com/bitminetech/asm-libp2p/blob/74c59e837cdd949584616db2f6f4742cbd486778/include/state.inc).

### Proofs

- `equal` covers readiness, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/conn-pending.md).
- The [reference cases](../../verification/conn-pending/ReferenceVectors.lean) and [direct vectors](../../verification/conn-pending/vectors.c) cover 16,416 combinations of chain length, candidate position, control bits, receive credit, queue, muxer, window and pending control counts.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ConnPending.ARM64.equal`](../../lean/Proofs/ConnPendingARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnPendingARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ConnPending.X86_64.equal`](../../lean/Proofs/ConnPendingX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnPendingX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ConnPending.RISCV64.equal`](../../lean/Proofs/ConnPendingRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnPendingRISCV64Equal.lean) | Linux |

## Type `Chunk`

A heap block of bytes queued on a stream.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `next` | u64 | Heap offset of the next chunk, or NONE |
| 24 | `len` | u64 | Bytes of data |
| 32 | `done` | u64 | Bytes already framed and sent |
| 40 | `data` | `len` bytes | The bytes |

### Rules

- The offsets are from the block start; a chunk is referred to by the state offset of its usable bytes.
- A chunk is freed when all its bytes are framed.


## Type `SendAction`

Bytes the shell writes to the socket of a connection.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `conn` | u64: a handle ([`Handle`](node.md#type-handle)) | The connection |
| 24 | `count` | u64 | Bytes |
| 32 | `data` | `count` bytes | The bytes |

### Rules

- Kind `LIBP2P_ACTION_SEND`; the size covers the bytes.
- The shell writes the bytes of a connection in the order of its SEND actions.
- The shell answers with SENT events as bytes go out.
- A connection never has more than `send_window` bytes with the shell.


## Test vectors

- Chunk delivery [reference vectors](../../verification/chunk-take/ReferenceVectors.lean) and [direct vectors](../../verification/chunk-take/vectors.c) cover all eight shifts, boundary lengths, partial sends, queue removal and buddy merges.
- Scenarios of [tests/runner/runner.c](../../tests/runner/runner.c): yamux, mplex, fallback, mplex_first, streams_yamux, streams_mplex.
- The shell loop test ([tests/shell/loop.c](../../tests/shell/loop.c)): 256 KiB both ways, past the first yamux window.
- transport-interop of libp2p/test-plans ([tests/interop/](../../tests/interop/)): yamux with 16 implementations, mplex with 12.

## Results

<!-- CI generates the tick table for each function here. -->

### `libp2p_mux_feed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mux_data`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mux_end_frame`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mux_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mux_rst`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mux_error`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_yamux_feed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_yamux_frame`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_yamux_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mplex_feed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mplex_frame`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_yamux_header`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_mplex_header`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  | ✅ | ✅ | ✅ |
| ARM64 |  | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_chunk_take`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_yamux_emit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mplex_emit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mux_gather`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_drain`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_drain_conn`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_out_drop`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn_pending`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |
