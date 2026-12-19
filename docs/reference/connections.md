# Connections

Multistream select, upgrades and peers.

## Contents

### Functions

- [`libp2p_ms_put`](#function-libp2p_ms_put): writes a multistream message.
- [`libp2p_ms_put_proto`](#function-libp2p_ms_put_proto): writes the message of a protocol ID.
- [`libp2p_ms_take`](#function-libp2p_ms_take): reads bytes into a multistream message.
- [`libp2p_ms_is`](#function-libp2p_ms_is): compares the multistream message with a string.
- [`libp2p_conn_new`](#function-libp2p_conn_new): takes a connection slot.
- [`libp2p_conn_handle`](#function-libp2p_conn_handle): gives the handle of a connection.
- [`libp2p_conn_free`](#function-libp2p_conn_free): frees a connection slot.
- [`libp2p_conn_out`](#function-libp2p_conn_out): queues a multistream message on a connection.
- [`libp2p_conn_teardown`](#function-libp2p_conn_teardown): ends everything above the socket of a connection.
- [`libp2p_conn_close`](#function-libp2p_conn_close): closes a live connection.
- [`libp2p_conn_send_close`](#function-libp2p_conn_send_close): gives the CLOSE action of a connection.
- [`libp2p_on_accepted`](#function-libp2p_on_accepted): handles ACCEPTED.
- [`libp2p_on_dial`](#function-libp2p_on_dial): handles DIAL.
- [`libp2p_on_connected`](#function-libp2p_on_connected): handles CONNECTED.
- [`libp2p_on_dial_failed`](#function-libp2p_on_dial_failed): handles the DIAL_FAILED event.
- [`libp2p_on_closed`](#function-libp2p_on_closed): handles CLOSED.
- [`libp2p_on_sent`](#function-libp2p_on_sent): handles SENT.
- [`libp2p_on_disconnect`](#function-libp2p_on_disconnect): handles DISCONNECT.
- [`libp2p_on_received`](#function-libp2p_on_received): handles RECEIVED.
- [`libp2p_conn_live`](#function-libp2p_conn_live): tells whether a connection is live.
- [`libp2p_conn_process`](#function-libp2p_conn_process): handles the receive buffer of a connection.
- [`libp2p_conn_plain`](#function-libp2p_conn_plain): handles the plaintext of a transport message.
- [`libp2p_conn_propose_muxer`](#function-libp2p_conn_propose_muxer): proposes a muxer.
- [`libp2p_conn_ms`](#function-libp2p_conn_ms): handles one multistream message of a connection.
- [`libp2p_conn_opened`](#function-libp2p_conn_opened): opens a connection after its upgrade.
- [`libp2p_peer_find`](#function-libp2p_peer_find): finds a peer by ID.
- [`libp2p_id_less`](#function-libp2p_id_less): orders two peer IDs.
- [`libp2p_peer_conns`](#function-libp2p_peer_conns): counts the connections of a peer.
- [`libp2p_peer_other`](#function-libp2p_peer_other): finds another connection of a peer.
- [`libp2p_peer_bind`](#function-libp2p_peer_bind): binds an open connection to its peer.
- [`libp2p_peer_evict`](#function-libp2p_peer_evict): frees the oldest retained peer.
- [`libp2p_peer_release`](#function-libp2p_peer_release): frees a peer slot.
- [`libp2p_peer_down`](#function-libp2p_peer_down): ends a peer whose connection ended.

### Types

- [`Connection`](#type-connection): the slot of one TCP connection.
- [`Peer`](#type-peer): the slot of one peer.
- [`AcceptedEvent`](#type-acceptedevent): a new inbound socket.
- [`ConnectedEvent`](#type-connectedevent): a dial connected.
- [`DialFailedEvent`](#type-dialfailedevent): a dial did not connect.
- [`SentEvent`](#type-sentevent): the shell wrote bytes of SEND actions.
- [`ClosedEvent`](#type-closedevent): a socket closed.
- [`ReceivedEvent`](#type-receivedevent): bytes from a socket.
- [`DialEvent`](#type-dialevent): a request to dial a peer.
- [`DisconnectEvent`](#type-disconnectevent): a request to end a peer.
- [`DialAction`](#type-dialaction): a request to the shell to connect.
- [`AdoptAction`](#type-adoptaction): a request to the shell to keep an accepted socket.
- [`RefuseAction`](#type-refuseaction): a request to the shell to close an accepted socket.
- [`CloseAction`](#type-closeaction): a request to the shell to close a socket.
- [`PeerConnectedAction`](#type-peerconnectedaction): a peer connected.
- [`PeerDisconnectedAction`](#type-peerdisconnectedaction): a peer left.
- [`DialFailedAction`](#type-dialfailedaction): a dial failed.

### Constants

- `LIBP2P_PEER_CONNS`: open connections of one peer.
- `LIBP2P_RX_SIZE`: the receive buffer of a connection.
- `LIBP2P_REASON_CONNECT`: the TCP connection failed, or did not open within `handshake_ms`.
- `LIBP2P_REASON_HANDSHAKE`: the upgrade failed or timed out.
- `LIBP2P_REASON_PEER_ID`: the peer is not the one dialled.
- `LIBP2P_REASON_LIMIT`: a table or the heap is full.
- `LIBP2P_REASON_PROTOCOL`: the peer refused every proposed protocol.
- `LIBP2P_REASON_NO_PEER`: the peer is not connected.
- `LIBP2P_REASON_CLOSED`: the connection closed.
- `LIBP2P_REASON_DUPLICATE`: a connection to the same peer was kept instead.

## Spec

- Document: [connections/README.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/connections/README.md), libp2p/specs at commit c750236; and [multistream-select](https://github.com/multiformats/multistream-select/blob/9a1fbe8edadebea223f47102f1913b8026c23a1c/README.md), multiformats/multistream-select at commit 9a1fbe8.
- Section: Upgrading Connections, Protocol Negotiation (multistream-select 1.0), simultaneous open of TCP connections.

## Function `libp2p_ms_put`

Encodes a multistream payload with its unsigned varint length.

### Signature

```
libp2p_ms_put(slice, source, encoded) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slice` | input | two little-endian u64 words giving byte count `n` and byte offset `off` |
| `source` | input | byte buffer covering at least `off + n` bytes |
| `encoded` | output | 144-byte buffer holding a little-endian u64 length and up to 136 frame bytes |

### Returns

- Status 0 on completion.

### Caller must

- Supply eight-byte aligned pointers and nonwrapping extents with `off < 8` and `n ≤ 134`. Callers can align the source address down and pass its low three bits as the offset.
- Keep code and inputs stable throughout the call. Give the function exclusive use of the output, disjoint from both inputs, executable code and return storage.
- Include the newline in the slice when required by the protocol.

### Function does

- Prefixes the selected bytes with the EthLib varint encoding of `n`. The prefix occupies one byte through 127 and two bytes above it.
- Writes the framed size to the first output word and the frame starting at byte 8.

### Function never

- Reads payload data outside the slice, changes unused output bytes, calls a helper or performs I/O.

### Effects

- The caller owns all buffers and publishes only the indicated frame bytes. The count, offset and addresses are public. Payload values affect the result without changing control flow or the sequence of memory addresses.

### Limits

- Stack use is 8 bytes on x86-64 including its return address and zero on ARM64 and RISC-V.
- At most `6n + 19` instructions on ARM64, `6n + 20` on x86-64 and `7n + 18` on RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_ms_put` uses the Section 6 core ABI. Argument order is `slice`, `source`, `encoded`.

### Reference

- [Framing and output layout](../../lean/Reference/MsPut.lean) use [EthLib Varint.encode](../models/varint-put.md) at `1db5572e8a2fe0b0404741f619511cb9f2a496ef` and the multistream wire format in [the connection requirements](https://github.com/bitminetech/asm-libp2p/blob/9f31434531b7693caca1e537d83e24447eb2aaf0/docs/reference/connections.md#function-libp2p_ms_put). The 136-byte frame capacity follows `S_MS_CAP`.

### Proofs

- [`Libp2p.MsPut.ARM64.equal`](../../lean/Proofs/MsPutARM64Equal.lean) establishes the [full ARM64 statement](../../lean/Requirements/MsPutARM64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.MsPut.X86_64.equal`](../../lean/Proofs/MsPutX86_64Equal.lean) establishes the [full X86_64 statement](../../lean/Requirements/MsPutX86_64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.MsPut.RISCV64.equal`](../../lean/Proofs/MsPutRISCV64Equal.lean) establishes the [full RISCV64 statement](../../lean/Requirements/MsPutRISCV64Equal.lean) for Linux.
- The [linked check](../../verification/ms-put/check-linked.py) binds both production callers, the direct vector entry and the leaf image. Caller preconditions remain obligations of the containing functions. The RISC-V proof assumes the documented Linux user-mode mapping and ordinary RAM grants, including the fetch window at the return.
- [Reference cases](../../verification/ms-put/ReferenceVectors.lean) and [direct cases](../../verification/ms-put/vectors.c) cover all lengths and offsets with four payload patterns and check preservation of the unused tail.

## Function `libp2p_ms_put_proto`

Encodes a protocol ID with its multistream length and terminating newline.

### Signature

```
libp2p_ms_put_proto(slice, source, encoded) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slice` | input | two little-endian u64 words giving byte count `n` and byte offset `off` |
| `source` | input | byte buffer covering at least `off + n` bytes |
| `encoded` | output | 144-byte buffer holding a little-endian u64 length and up to 136 frame bytes |

### Returns

- Status 0 on completion.

### Caller must

- Supply eight-byte aligned pointers and nonwrapping extents with `off < 8` and `n ≤ 128`. The caller aligns the source address down and pass its low three bits as the offset.
- Keep code and inputs stable throughout the call. Give the function exclusive use of the output, disjoint from both inputs, executable code and return storage.
- Supply the protocol ID without a trailing newline. The maximum length follows `LIBP2P_MAX_PROTOCOL`.

### Function does

- Prefixes the selected bytes with the EthLib varint encoding of `n + 1` and appends one byte of value 10. Protocol IDs of 127 or 128 bytes need two prefix bytes.
- Writes the framed size to the first output word and the frame starting at byte 8.

### Function never

- Reads payload data outside the slice, changes unused output bytes, calls a helper or performs I/O.

### Effects

- The caller owns all buffers and publishes only the indicated frame bytes. The count, offset and addresses are public. Payload values affect the result without changing control flow or the sequence of memory addresses.

### Limits

- Stack use is 8 bytes on x86-64 including its return address and zero on ARM64 and RISC-V.
- At most `6n + 21` instructions on ARM64, `6n + 21` on x86-64 and `7n + 21` on RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_ms_put_proto` uses the Section 6 core ABI. Argument order is `slice`, `source`, `encoded`.

### Reference

- [Framing and output layout](../../lean/Reference/MsProtoPut.lean) use [EthLib Varint.encode](../models/varint-put.md) at `1db5572e8a2fe0b0404741f619511cb9f2a496ef` and the multistream wire format in [the connection requirements](https://github.com/bitminetech/asm-libp2p/blob/c87d17468f4b80690521bf3945671a6e83089928/docs/reference/connections.md#function-libp2p_ms_put_proto). The 136-byte frame capacity follows `S_MS_CAP`.

### Proofs

- [`Libp2p.MsProtoPut.ARM64.equal`](../../lean/Proofs/MsProtoPutARM64Equal.lean) establishes the [full ARM64 statement](../../lean/Requirements/MsProtoPutARM64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.MsProtoPut.X86_64.equal`](../../lean/Proofs/MsProtoPutX86_64Equal.lean) establishes the [full X86_64 statement](../../lean/Requirements/MsProtoPutX86_64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.MsProtoPut.RISCV64.equal`](../../lean/Proofs/MsProtoPutRISCV64Equal.lean) establishes the [full RISCV64 statement](../../lean/Requirements/MsProtoPutRISCV64Equal.lean) for Linux.
- The [linked check](../../verification/ms-put-proto/check-linked.py) binds the production stream caller, the direct vector entry and the leaf image. Caller preconditions remain obligations of the containing functions. The RISC-V proof assumes the documented Linux user-mode mapping and ordinary RAM grants, including the fetch window at the return.
- [Reference cases](../../verification/ms-put-proto/ReferenceVectors.lean) and [direct cases](../../verification/ms-put-proto/vectors.c) cover all lengths and offsets with four payload patterns and check preservation of the unused tail.

## Function `libp2p_ms_take`

Consumes the next part of a length-prefixed multistream message.

### Signature

```
libp2p_ms_take(ms, source, transfer) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ms` | state | Negotiation record with three u64 words for state, held byte count and saved prefix width, then the message buffer |
| `source` | input | Aligned base of the source span, including any skipped leading bytes |
| `transfer` | state | Five u64 words for capacity, source offset, available bytes, consumed bytes and outcome |

### Caller must

- Provide separate, eight-byte aligned spans with exclusive access to both state records.
- Set capacity to 136 for a stream or 160 for a connection. The held count must fit the capacity.
- Give the offset of the first available byte from the aligned base, from 0 through 7. Supply the full offset plus available length without address wrap.

### Function does

- Appends one byte at a time and checks the length prefix after each append.
- Returns status zero. The last two words of `transfer` give the consumed count and outcome. Outcome 0 requests more bytes, 1 reports a complete newline-terminated message and 2 reports an invalid or oversized message.
- Saves the prefix width on reaching the declared end of a nonempty message, including when the final byte fails the newline check.

### Function never

- Modifies the source, consumes the following message, or calls another function.

### Effects

- Publishes the held count after each copied byte. A partial or rejected frame retains the copied bytes. The caller controls when to reset or publish the record.

### Limits

- Uses eight stack bytes on x86-64 for the return address and none on ARM64 or RISC-V.
- Scans up to ten prefix bytes after each append. For `n` available bytes, all three paths retire at most `27 + 180*n` instructions.

### ABI

- Role: L0.
- Symbol: `libp2p_ms_take`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ms`, `source`, `transfer`.

### Reference

- The [incremental reader](../../lean/Reference/MsTake.lean) uses the [EthLib varint adapter](../../lean/Reference/VarintGet.lean). See the [model and checks](../models/ms-take.md).

### Proofs

- [`Libp2p.MsTake.ARM64.equal`](../../lean/Requirements/MsTakeARM64Equal.lean) covers all nine claims for ARM64.
- [`Libp2p.MsTake.X86_64.equal`](../../lean/Requirements/MsTakeX86_64Equal.lean) covers all nine claims for x86-64.
- [`Libp2p.MsTake.RISCV64.equal`](../../lean/Requirements/MsTakeRISCV64Equal.lean) covers all nine claims for RISC-V.

## Function `libp2p_ms_is`

Compares the payload held in a negotiation record with a byte string.

### Signature

```
libp2p_ms_is(ms, bytes, length, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ms` | input | negotiation record with three little-endian u64 header words followed by at least 136 accessible bytes |
| `bytes` | input | byte string with the extent given by `length` when that value is at most 128 |
| `length` | input | pointer to an eight-byte little-endian u64 |
| `result` | output | pointer to an eight-byte little-endian u64 Boolean |

### Caller must

- Pass eight-byte aligned pointers.
- Keep the result disjoint from the input buffers and provide private stack space for the call.

### Function does

- Reads the held byte count and the length of the leading wire header at record offsets 8 and 16.
- Writes 1 if the header ends within the held extent, the held extent is at most 136, and the remaining bytes exactly equal the given string. The comparison includes any newline. Writes 0 otherwise.
- Returns status 0 after writing the result. A requested length above 128 takes the false path before either payload is accessed.

### Function never

- Modifies an input or makes an OS call.

### Limits

- Stack including callees is at most 88 bytes on x86-64, including the entry return address, and at most 80 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_ms_is`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ms`, `bytes`, `length`, `result`.

### Reference

- [Negotiation comparison](../../lean/Reference/MsIs.lean) uses the [pinned EthLib byte reader](../models/ms-is.md).

### Proofs

- The [ARM64](../../lean/Requirements/MsIsARM64Equal.lean), [x86-64](../../lean/Requirements/MsIsX86_64Equal.lean) and [RISC-V](../../lean/Requirements/MsIsRISCV64Equal.lean) statements cover the result, ABI, memory, termination, interleavings, public traces, disclosure, timing and effects through both comparator calls.

## Function `libp2p_conn_new`

Reserves a connection slot and, for TCP, a receive buffer.

### Signature

```
libp2p_conn_new(state, request, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Node state with the connection table and receive heap |
| `request` | input | Two u64 words holding the flags and current time |
| `out` | output | One u64 word holding a state-relative connection offset or zero |

### Caller must

- Supply a valid slot table and heap with allocator permissions, the current time and the transport flag. Keep the input stable and provide separate writable state, output and private stack storage.

### Function does

- Allocates the first free slot, increments its generation modulo 2³² and clears its payload. If the table is full, writes zero to `out`.
- Uses the stored flags directly. Bit 0 is `CF_OUTBOUND` and bit 10 is `CF_QUIC`. All other bits are clear.
- For TCP, requests 65,552 bytes from the heap. If allocation fails, clears the phase, keeps the new generation and writes zero to `out`. QUIC uses the receive storage in asm-quic.
- On success, sets DIALING, installs the flags and absent peer, stream and cursor values, sets the deadline to the current time plus `handshake_ms` modulo 2⁶⁴, and increments the live count.
- Returns status zero on every path. Callers read the offset from `out` and add the state address only for a nonzero offset.

### Function never

- Calls the OS or publishes a live connection after a failed allocation.

### Limits

- Uses 80 bytes of stack on each ISA, including the incoming return address on x86-64. Each nested call pushes an additional eight-byte return address on x86-64.

### ABI

- Role: L0.
- This local function follows the core ABI in section 6 of ARCHITECTURE.md. The buffers are eight-byte aligned and disjoint. The three arguments are `state`, `request` and `out` in that order.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/conn-new.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ConnNew.ARM64.equal`](../../lean/Proofs/ConnNewARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnNewARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ConnNew.X86_64.equal`](../../lean/Proofs/ConnNewX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnNewX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ConnNew.RISCV64.equal`](../../lean/Proofs/ConnNewRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnNewRISCV64Equal.lean) | Linux |

## Function `libp2p_conn_handle`

Gives the handle of a connection slot.

### Signature

```
libp2p_conn_handle(state, input, output) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Mapped [State](node.md#type-state) containing the initialized connection table |
| `input` | input | Address of an aligned little-endian u64 containing the selected connection's byte offset from State |
| `output` | output | Address of a separate aligned little-endian u64 for the packed handle |

The caller supplies an existing record from a validated connection table. The
input and output words and the call frame are disjoint from State and each
other.

### Function does

- Gives the index and generation of the slot as a [`Handle`](node.md#type-handle).
- Returns `LIBP2P_OK` (zero).

### Function never

- Makes an OS call.

### Limits

- Peak stack use: 72 bytes on x86-64, including both return addresses, 48 bytes on ARM64 and 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_conn_handle`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `input`, `output`.

See the [connection handle model](../models/conn-handle.md).

## Function `libp2p_conn_free`

Frees a connection slot and its receive buffer.

### Signature

```
libp2p_conn_free(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | [Node state](node.md#type-state) including connection slots and heap |
| `request` | input | One little-endian u64 offset from the state base to a [Connection](#type-connection) record |

### Returns

- Returns zero on completion.

### Caller must

- Supply separate eight-byte-aligned buffers with independently established extents and exclusive access to state. Provide a valid stack apart from the arguments and code.
- Select a complete, live, eight-byte-aligned 1680-byte connection record before the heap and beyond the fixed allocator fields. Finish all outstanding accesses. The receive offset must be zero or identify a private allocation meeting [heap release](node.md#function-libp2p_heap_free) requirements.
- Maintain a positive live count bounded by the configured connection capacity. The [configuration](node.md#type-config) requires at least as many peer slots as connection slots and limits peers to 65535.

### Function does

- Clears the receive offset and the four-byte phase, decrements the live count once and releases the previous receive allocation. A zero offset skips heap edits.

### Function never

- Changes the generation or other fields of the connection, writes the request, retains a request pointer or makes an OS call.

### Effects

- Invalidates the connection handle. The allocator may reuse the released storage. The caller remains responsible for transport teardown and protection of stale contents.

### Limits

- Including the callee, at most 937 modeled instructions on ARM64, 944 on x86-64 and 946 on RISC-V. The corresponding stack bounds are 32, 24 and 16 bytes including both x86-64 return addresses.
- Buffer and stack addresses, record offset and allocation metadata are public. The [model](../models/conn-free.md) describes the timing and memory assumptions.

### ABI

- Role: L0.
- Symbol: `libp2p_conn_free`, local to its object.
- Pass pointers to `state` and `request` in that order and return a u64 status under the section 6 core ABI.

### Reference

- The [Lean reference](../../lean/Reference/ConnFree.lean) implements the [pinned release requirement](https://github.com/bitminetech/asm-libp2p/blob/978f9e56e94abeee06ee4ecfd18b64f181669b62/docs/reference/connections.md#function-libp2p_conn_free) with [heap release](../../lean/Reference/HeapFree.lean).

### Proofs

- [Libp2p.ConnFree.X86_64.equal](../../lean/Requirements/ConnFreeX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ConnFree.ARM64.equal](../../lean/Requirements/ConnFreeARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ConnFree.RISCV64.equal](../../lean/Requirements/ConnFreeRISCV64Equal.lean) covers Linux.
- The [linked checker](../../verification/conn-free/check-linked.py) checks both functions and all six production call sites.

## Function `libp2p_conn_out`

Queues one multistream message in the connection output buffer.

### Signature

```
libp2p_conn_out(conn, source, slice) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | 1680-byte [connection slot](#type-connection) |
| `source` | input | byte buffer covering at least `off + n` bytes |
| `slice` | input | two little-endian u64 words giving length `n` and byte offset `off` |

### Returns

- Status 0 after the entire frame is queued. Status 1 if the complete frame does not fit, leaving the connection unchanged.

### Caller must

- Supply eight-byte aligned pointers, nonwrapping extents, `off < 8`, `n ≤ 134` and a valid connection with `raw ≤ used ≤ 768`. Include the newline in the selected bytes when the protocol requires it.
- Keep the inputs stable and disjoint from the writable connection and private stack. Provide exclusive access to both writable regions and keep them separate from each other, executable code and the caller's return storage.

### Function does

- Calls [the multistream encoder](#function-libp2p_ms_put) on the selected slice in private storage, then asks `libp2p_noise_out` to reserve the complete encoded length.
- On success, appends the length prefix and payload at the previous output end. Advances the used length and, when transport is inactive, the raw length to the new end.

### Function never

- Publishes a partial frame, modifies the input or performs I/O.

### Effects

- The caller owns the queued bytes. Addresses, message length and offset, existing used length, transport mode and status are public. The private stack can retain message data after return.

### Limits

- The frame uses at most 136 bytes of output. Peak stack use is 176 bytes on ARM64 and RISC-V and 184 bytes on x86-64 including the incoming and nested return addresses.
- The execution including both callees takes at most `12n + 70` instructions on ARM64 and x86-64 and `14n + 70` on RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_conn_out` uses the Section 6 core ABI. Argument order is `conn`, `source`, `slice`.

### Reference

- The [reference](../../lean/Reference/ConnOut.lean) combines [EthLib framing](../../lean/Reference/MsPut.lean) with the [reservation contract](../../lean/Requirements/NoiseOut.lean) and the [pinned connection requirements](https://github.com/bitminetech/asm-libp2p/blob/6ebb717a325197760481987ce2c3b62b5f32ca90/docs/reference/connections.md#function-libp2p_conn_out).

### Proofs

- [`Libp2p.ConnOut.ARM64.equal`](../../lean/Proofs/ConnOutARM64Equal.lean) establishes the [full statement](../../lean/Requirements/ConnOutARM64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.ConnOut.X86_64.equal`](../../lean/Proofs/ConnOutX86_64Equal.lean) establishes the [full statement](../../lean/Requirements/ConnOutX86_64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.ConnOut.RISCV64.equal`](../../lean/Proofs/ConnOutRISCV64Equal.lean) establishes the [full statement](../../lean/Requirements/ConnOutRISCV64Equal.lean) for Linux.
- The [machine models and assumptions](../models/conn-out.md) cover the complete call sequence. The [reference cases](../../verification/conn-out/ReferenceVectors.lean) and [direct vectors](../../verification/conn-out/vectors.c) cover every accepted length and offset, both modes and six capacity cases including exact fit and one byte short.

## Function `libp2p_conn_teardown`

Ends the streams of one connection, updates its peer or pending dial and releases its receive storage.

### Signature

```
libp2p_conn_teardown(state, request, actions, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Writable node state containing the [connection](#type-connection), stream, peer and heap tables |
| `request` | input | Two little-endian u64 words holding the reason and the connection byte offset from the start of state |
| `actions` | state | Writable action list with its current capacity, offset and used count |
| `now` | input | One little-endian u64 holding the current time |

### Returns

- Returns 0. A full action list can suppress a notification. Cleanup still completes.

### Caller must

- Supply four separate, eight-byte-aligned buffers without address wraparound. Give this call exclusive access and keep the inputs stable.
- Supply a live connection, a finite list of distinct owned streams, valid heap and peer tables, and the nested call inputs described in the [model](../models/conn-teardown.md).

### Function does

- Ends each stream with the CLOSED reason, following the connection head after each removal.
- Detaches the connection from its peer. For a primary connection, looks for a replacement. If one exists, updates the primary index, direction and address, then opens the gossip stream on the replacement. Otherwise it runs peer departure. A secondary connection leaves the peer in place.
- Marks an unreported outbound dial as reported and attempts to emit DIAL_FAILED with its tag and the supplied reason.
- Releases the receive buffer and clears the receive, output and parser fields.

### Function never

- Makes an OS call or changes the request or time buffers.

### Limits

- Processes at most 256 streams. The local path retires at most 150 instructions plus 96 per stream. The six callees have separate bounds in the [model](../models/conn-teardown.md).
- Reserves 240 bytes on ARM64 and RISC-V and 248 on x86-64, plus up to 2,048 bytes for nested calls. The incoming x86-64 return address occupies another eight bytes.

### ABI

- Role: L0.
- Symbol: `libp2p_conn_teardown`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `actions`, `now`.

### Reference

- The [Lean reference](../../lean/Reference/ConnTeardown.lean) defines the order of calls and writes for each route.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/conn-teardown.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ConnTeardown.ARM64.equal`](../../lean/Proofs/ConnTeardownARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnTeardownARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ConnTeardown.X86_64.equal`](../../lean/Proofs/ConnTeardownX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnTeardownX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ConnTeardown.RISCV64.equal`](../../lean/Proofs/ConnTeardownRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnTeardownRISCV64Equal.lean) | Linux |

## Function `libp2p_conn_close`

Ends a live connection and arranges a transport close.

### Signature

```
libp2p_conn_close(state, request, actions, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Writable node state with a connection table |
| `request` | input | Two little-endian u64 words containing the reason and connection offset from the start of state |
| `actions` | state | Writable action list with its header |
| `now` | input | Little-endian u64 time |

### Returns

- Returns zero. A pending close stays recorded when the action list has insufficient space.

### Caller must

- Provide four disjoint, eight-byte-aligned buffers without address wraparound. Keep the inputs stable, provide exclusive access to writable buffers and reserve private stack space.
- Select a complete initialized slot and meet the [nested call requirements](../models/conn-close.md).

### Function does

- For phases 1 through 6, tears down the connection, changes the phase to CLOSING, preserves the generation and computes the handle.
- Calls `libp2p_conn_send_close` to queue CLOSE or set the pending bit. Other phases leave the buffers unchanged.

### Function never

- Releases the slot, changes either input or makes an OS call. The slot remains allocated until CLOSED.

### Limits

- The local frame uses 64 bytes on ARM64 and RISC-V and 72 bytes on x86-64 plus its incoming return address. Reserve another 3,072 bytes for nested calls.
- The local body retires at most 38 instructions on ARM64, 37 on x86-64 and 39 on RISC-V. Nested bounds apply separately.

### ABI

- Role: L0.
- The local symbol follows the core ABI in ARCHITECTURE.md section 6. Pass the pointers in the order `state`, `request`, `actions`, `now`.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/conn-close.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ConnClose.ARM64.equal`](../../lean/Proofs/ConnCloseARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnCloseARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ConnClose.X86_64.equal`](../../lean/Proofs/ConnCloseX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnCloseX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ConnClose.RISCV64.equal`](../../lean/Proofs/ConnCloseRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnCloseRISCV64Equal.lean) | Linux |

## Function `libp2p_conn_send_close`

Gives CLOSE for a connection, or keeps a flag for the drain.

### Signature

```
libp2p_conn_send_close(conn, actions, handle) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | input/output | One 1,680-byte [Connection](#type-connection) slot |
| `actions` | input/output | Action list with a 24-byte header |
| `handle` | input | One eight-byte connection handle |

### Returns

- Returns zero after recording the obligation in the connection or appending a CLOSE action.

### Caller must

- Provide disjoint, eight-byte aligned buffers with nonwrapping extents.
- Supply the handle of this connection.
- Give the call exclusive access to the connection and action list.
- Supply a valid action header with an aligned byte part and an aligned used count within the declared extent.

### Function does

- Sets `CF_NEED_CLOSE` for QUIC so the gather pass can send the close.
- Sets the same flag for TCP when fewer than 24 bytes remain in the action list.
- Otherwise appends one 24-byte TCP CLOSE action with the handle and clears the flag.

### Function never

- Drops the close request when the action list is full.
- Changes the connection generation or phase.
- Submits an OS operation or retains a borrowed pointer.

### Effects

- Updates the flags at byte eight of the connection.
- Writes only the count and new record when appending.
- Leaves delivery to the enclosing operation after commit.

### Limits

- Executes at most 24 instructions on each ISA.
- Uses eight bytes for the x86-64 return address and no private stack storage.

### ABI

- Role: L0.
- Local core symbol `libp2p_conn_send_close`.
- Takes pointers in signature order using the core ABI.

### Reference

- [Connection close transition](../../lean/Reference/ConnSendClose.lean) and [entry and outcome requirements](../../lean/Requirements/ConnSendClose.lean).

### Proofs

- `equal` covers the transition, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/conn-send-close.md).
- [Reference vectors](../../verification/conn-send-close/ReferenceVectors.lean) and [direct vectors](../../verification/conn-send-close/vectors.c) cover 12,544 cases.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ConnSendClose.ARM64.equal`](../../lean/Proofs/ConnSendCloseARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnSendCloseARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ConnSendClose.X86_64.equal`](../../lean/Proofs/ConnSendCloseX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnSendCloseX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ConnSendClose.RISCV64.equal`](../../lean/Proofs/ConnSendCloseRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnSendCloseRISCV64Equal.lean) | Linux |

## Function `libp2p_on_accepted`

Takes a new inbound connection, or refuses it.

### Signature

```
libp2p_on_accepted(state, event, actions, clock) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | in/out | Instance buffer |
| `event` | input | Checked [AcceptedEvent](#type-acceptedevent) |
| `actions` | in/out | Action list with a 24-byte header |
| `clock` | input | Eight-byte buffer holding the current time in milliseconds |

### Caller must

- Pass aligned buffers with exclusive access to state and the action list. Keep the event and clock readable and separate from writes.
- Set the action-list offset to 24 and supply a valid byte count divisible by eight. Match the table and heap metadata required by [connection allocation](#function-libp2p_conn_new) and, on rollback, [release](#function-libp2p_conn_free).

### Function does

- Tries to allocate an inbound TCP connection. If allocation fails, appends a 24-byte REFUSE with the event token when it fits.
- Copies the 32-byte address into the new slot, changes its phase to SECURITY, and appends a 32-byte ADOPT with the token and connection handle when it fits.
- Releases the new connection and its receive buffer if ADOPT cannot fit. Leaves the action list unchanged when the required record cannot fit.
- Returns `LIBP2P_OK` on every path. The action list carries the socket decision.

### Function never

- Makes an OS call.

### Limits

- The handler uses 80 bytes of private stack on every ISA, including the return address on x86-64. Nested calls need their own stack space.

### ABI

- Role: L0.
- The local symbol `libp2p_on_accepted` uses the core ABI in section 6 of ARCHITECTURE.md.
- The four pointer arguments are `state`, `event`, `actions`, and `clock`, in that order.

### Verification

The [model notes](../models/on-accepted.md) describe the machine assumptions, trace and checks for the [reference](../../lean/Reference/OnAccepted.lean).

- [`Libp2p.OnAccepted.ARM64.equal`](../../lean/Proofs/OnAcceptedARM64Equal.lean) proves the [requirements](../../lean/Requirements/OnAcceptedARM64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.OnAccepted.X86_64.equal`](../../lean/Proofs/OnAcceptedX86_64Equal.lean) proves the [requirements](../../lean/Requirements/OnAcceptedX86_64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.OnAccepted.RISCV64.equal`](../../lean/Proofs/OnAcceptedRISCV64Equal.lean) proves the [requirements](../../lean/Requirements/OnAcceptedRISCV64Equal.lean) for Linux.

## Function `libp2p_on_dial`

Starts an outbound TCP or QUIC connection.

### Signature

```
libp2p_on_dial(state, event, actions, clock) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | in/out | Instance buffer |
| `event` | input | Checked [DialEvent](#type-dialevent) |
| `actions` | in/out | Action list with a 24-byte header |
| `clock` | input | Eight-byte buffer holding the current time in milliseconds |

### Caller must

- Pass aligned buffers with exclusive access to state and the action list. Keep the event and clock readable and separate from writes.
- Set the action-list offset to 24 and supply a valid byte count divisible by eight. Match the table and heap metadata required by [connection allocation](#function-libp2p_conn_new) and, on rollback, [release](#function-libp2p_conn_free).
- Supply a DIAL event of at least 128 bytes with a peer ID length from 0 through 48. Enable QUIC before requesting a QUIC dial.

### Function does

- Allocates an outbound connection for the requested transport. If allocation fails and 32 bytes are available, appends DIAL_FAILED with the tag and reason LIMIT.
- Stores the tag, address, peer ID length and exactly the declared peer ID bytes in the new slot.
- For TCP, appends a 56-byte DIAL with the handle and address. If the action cannot fit, releases the new slot and receive buffer.
- For QUIC, stores the socket ID and marks the dial new. `libp2p_quic_gather` issues the asm-quic DIAL later.
- Returns `LIBP2P_OK` on every path. Leaves the action list unchanged when no action fits.

### Function never

- Makes an OS call.

### Limits

- The handler uses 80 bytes of private stack on every ISA, including the return address on x86-64. Nested calls need their own stack space.

### ABI

- Role: L0.
- The local symbol `libp2p_on_dial` uses the core ABI in section 6 of ARCHITECTURE.md.
- The four pointer arguments are `state`, `event`, `actions`, and `clock`, in that order.

### Verification

The [model notes](../models/on-dial.md) describe the machine assumptions, trace and checks for the [reference](../../lean/Reference/OnDial.lean).

- [`Libp2p.OnDial.ARM64.equal`](../../lean/Proofs/OnDialARM64Equal.lean) proves the [requirements](../../lean/Requirements/OnDialARM64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.OnDial.X86_64.equal`](../../lean/Proofs/OnDialX86_64Equal.lean) proves the [requirements](../../lean/Requirements/OnDialX86_64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.OnDial.RISCV64.equal`](../../lean/Proofs/OnDialRISCV64Equal.lean) proves the [requirements](../../lean/Requirements/OnDialRISCV64Equal.lean) for Linux.

## Function `libp2p_on_connected`

Starts the upgrade of a dial that connected.

### Signature

```
libp2p_on_connected(state, proposal, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized [State](node.md#type-state) with its connection slots |
| `proposal` | input | 32 bytes containing both framed protocol names and four unused bytes |
| `event` | input | [ConnectedEvent](#type-connectedevent) with at least 24 accessible bytes |

### Returns

- Returns zero when the event is ignored or the upgrade starts.
- Returns `LIBP2P_BUFFER_TOO_SMALL` (1) without changing state if a matching dialing TCP connection has fewer than 28 free queue bytes.

### Caller must

- Pass separate eight-byte-aligned buffers with exclusive write access to state.
- Establish connection geometry and accessible state extent independently of the event handle. Live connections have at most 768 queued bytes and dialing TCP connections have no active Noise transport.
- Provide both complete multistream frames in the checked order. The event dispatcher supplies the linked proposal and the checked event.

### Function does

- Checks the slot index, generation, phase and QUIC flag. Ignores stale handles, other phases and QUIC connections.
- Starts an eligible TCP upgrade by appending the multistream header and `/noise`, setting the phase to SECURITY and marking the header sent.

### Function never

- Queues a partial proposal, consumes previously queued bytes or makes an OS call.

### Effects

- On success for a matching dial, increases the queued length by 28, sets the raw prefix length to that new length and updates only the phase, sent flag and appended payload.

### Limits

- Executes at most 260 instructions. No private stack is needed. The x86-64 return address occupies eight bytes.

### ABI

- Role: L0.
- Local core symbol `libp2p_on_connected` takes three pointers in signature order using the core ABI.

### Reference

- The [CONNECTED reference](../../lean/Reference/OnConnected.lean) uses [connection geometry](../../lean/Reference/Conn.lean) and [multistream framing](../../lean/Reference/MsPut.lean) with the [pinned EthLib encoder](../../lean/Imports/ethlib/README.md).
- The [requirements](../../lean/Requirements/OnConnected.lean) specify valid state and the outcome of a capacity check.

### Proofs

- `equal` covers the transition, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/on-connected.md).
- [Reference vectors](../../verification/on-connected/ReferenceVectors.lean) and [direct vectors](../../verification/on-connected/vectors.c) cover 18,456 cases.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.OnConnected.ARM64.equal`](../../lean/Proofs/OnConnectedARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnConnectedARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnConnected.X86_64.equal`](../../lean/Proofs/OnConnectedX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnConnectedX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnConnected.RISCV64.equal`](../../lean/Proofs/OnConnectedRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnConnectedRISCV64Equal.lean) | Linux |

## Function `libp2p_on_dial_failed`

Handles the shell’s report that a TCP dial failed.

### Signature

```
libp2p_on_dial_failed(state, handle, actions, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Writable node state with the connection table |
| `handle` | input | One little-endian u64 at offset 16 of the DIAL_FAILED event |
| `actions` | state | Writable action list including its header |
| `now` | input | One little-endian u64 holding the current time |

### Returns

- Returns 0, including for a stale handle. If the action list fills, cleanup continues.

### Caller must

- Supply separate eight-byte-aligned buffers with valid extents and no address wraparound. Keep the inputs stable and provide exclusive access to state, actions and private stack storage.
- Supply a valid connection table and meet the connection, stream, peer, heap and action requirements of the [nested calls](../models/on-dial-failed.md).

### Function does

- Checks the index, generation and phase with `libp2p_conn`. A stale handle or a QUIC connection leaves the buffers unchanged.
- Calls `libp2p_conn_teardown` with `LIBP2P_REASON_CONNECT` for a matching TCP connection in DIALING.
- Calls `libp2p_conn_free` once for a TCP match in DIALING or CLOSING. Other phases leave both writable buffers unchanged.

### Function never

- Changes the handle or time buffer, or makes an OS call.

### Limits

- Retires at most 34 local instructions on ARM64 and 33 on RISC-V and x86-64. The callees have separate bounds.
- Uses a 64-byte frame on ARM64 and RISC-V and 72 bytes on x86-64, plus the incoming return address on x86-64. The model reserves 3,072 additional bytes for nested calls.

### ABI

- Role: L0.
- The local symbol `libp2p_on_dial_failed` follows the core ABI in ARCHITECTURE.md section 6.
- Pass the buffer pointers in the order `state`, `handle`, `actions`, `now`.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/on-dial-failed.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.OnDialFailed.ARM64.equal`](../../lean/Proofs/OnDialFailedARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnDialFailedARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnDialFailed.X86_64.equal`](../../lean/Proofs/OnDialFailedX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnDialFailedX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnDialFailed.RISCV64.equal`](../../lean/Proofs/OnDialFailedRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnDialFailedRISCV64Equal.lean) | Linux |

## Function `libp2p_on_closed`

Releases a TCP connection after the shell reports CLOSED.

### Signature

```
libp2p_on_closed(state, handle, actions, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Writable node state with the connection table |
| `handle` | input | One little-endian u64 at offset 16 of the CLOSED event |
| `actions` | state | Writable action list including its header |
| `now` | input | One little-endian u64 holding the current time |

### Returns

- Returns 0, including for a stale handle. If the action list fills, cleanup continues.

### Caller must

- Supply separate eight-byte-aligned buffers with valid extents and no address wraparound. Keep the inputs stable and provide exclusive access to state, actions and private stack storage.
- Supply a valid connection table and meet the connection, stream, peer, heap and action requirements of the [nested calls](../models/on-closed.md).

### Function does

- Checks the index, generation and phase with `libp2p_conn`. A stale handle or a QUIC connection leaves the buffers unchanged.
- Calls `libp2p_conn_teardown` with `LIBP2P_REASON_CLOSED` for a matching TCP connection outside the CLOSING phase.
- Calls `libp2p_conn_free` once for every TCP match, including a connection already in CLOSING.

### Function never

- Changes the handle or time buffer, or makes an OS call.

### Limits

- Retires at most 32 local instructions on ARM64 and 31 on RISC-V and x86-64. The callees have separate bounds.
- Uses a 64-byte frame on ARM64 and RISC-V and 72 bytes on x86-64, plus the incoming return address on x86-64. The model reserves 3,072 additional bytes for nested calls.

### ABI

- Role: L0.
- The local symbol `libp2p_on_closed` follows the core ABI in ARCHITECTURE.md section 6.
- Pass the buffer pointers in the order `state`, `handle`, `actions`, `now`.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/on-closed.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.OnClosed.ARM64.equal`](../../lean/Proofs/OnClosedARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnClosedARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnClosed.X86_64.equal`](../../lean/Proofs/OnClosedX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnClosedX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnClosed.RISCV64.equal`](../../lean/Proofs/OnClosedRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnClosedRISCV64Equal.lean) | Linux |

## Function `libp2p_on_sent`

Accounts for the bytes that the shell sent.

### Signature

```
libp2p_on_sent(state, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized [State](node.md#type-state) with its connection part |
| `event` | input | Initialized 32-byte [SentEvent](#type-sentevent) |

### Returns

- Return 0 when the handle identifies a live connection.
- Return 2 when the handle is invalid, stale or inactive.

### Caller must

- Supply the aligned state and its valid connection table within an independently known extent.
- Supply the aligned event prefix and keep it readable for the call.
- Keep the two buffers separate from each other, the code and the private stack.
- Give the call exclusive access to the state and keep the event stable.

### Function does

- Resolve the handle using [connection lookup](node.md#function-libp2p_conn).
- Subtract the reported count from the live connection's in-flight count, saturating at zero.

### Function never

- Change state on a miss.
- Change the event or any other state field.
- Call the OS or queue an action.

### Effects

- The only state write on a hit is the eight-byte word at connection offset 144.

### Limits

- Allow 128 bytes below the entry stack pointer and the eight-byte return address on x86-64.
- Allow 96 stack bytes on ARM64 and 64 on RISC-V, including nested lookup.
- The [model](../models/on-sent.md) gives the instruction count for each path.

### ABI

- Role: L0.
- The object-local symbol is `libp2p_on_sent`.
- The core ABI takes `state` followed by `event` and returns a word status.

### Reference

- The [accounting reference](../../lean/Reference/OnSent.lean) uses the [pinned SENT rule](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/connections.md#function-libp2p_on_sent).

### Proofs

- `equal` covers the reference transition and shared baseline for [x86-64](../../lean/Requirements/OnSentX86_64Equal.lean), [ARM64](../../lean/Requirements/OnSentARM64Equal.lean) and [RISC-V](../../lean/Requirements/OnSentRISCV64Equal.lean).

## Function `libp2p_on_disconnect`

Ends a connected peer’s secondary connections before closing its primary.

### Signature

```
libp2p_on_disconnect(state, handle, actions, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Writable node state with the peer and connection tables |
| `handle` | input | One little-endian u64 peer handle from the [disconnect event](#type-disconnectevent) |
| `actions` | state | Writable action list and header |
| `now` | input | One little-endian u64 node time |

### Return value

Returns zero, including for a stale or disconnected handle.

### Caller must

- Pass four disjoint, eight-byte-aligned buffers with valid extents and no address wraparound. Keep the handle and clock stable. Own the writable state, action list and private stack exclusively.
- Supply initialized tables. For a connected peer, its primary connection index must be in range. Meet the [close requirements](#function-libp2p_conn_close) for each selected connection and reason CLOSED.

### Function does

- Checks the peer handle and connected state. A lookup miss changes no caller data.
- Finds the first active secondary in table order, closes it with reason CLOSED and repeats the search. Closes the primary with the same reason once the search finds no secondary. The close operation retains pending work when an action cannot fit.

### Function never

- Changes the handle or clock, closes a connection for another peer or makes an OS call.

### Limits

- The local frame uses 96 bytes on ARM64 and RISC-V and 104 bytes plus the incoming return address on x86-64. Reserve 3,200 additional bytes for callees.
- Each secondary leaves the active set before the next search. The number of closes is at most the number of connection slots. The local instruction bound is 32 plus 20 per search, with separate bounds for each nested call.

### ABI

- Role: L0.
- The local symbol follows the core ABI in ARCHITECTURE.md section 6. Pass the four buffer pointers in the declared order.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/on-disconnect.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.OnDisconnect.ARM64.equal`](../../lean/Proofs/OnDisconnectARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnDisconnectARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnDisconnect.X86_64.equal`](../../lean/Proofs/OnDisconnectX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnDisconnectX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnDisconnect.RISCV64.equal`](../../lean/Proofs/OnDisconnectRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnDisconnectRISCV64Equal.lean) | Linux |

## Function `libp2p_on_received`

Takes received bytes into the receive buffer of a connection.

### Signature

```
libp2p_on_received(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`ReceivedEvent`](#type-receivedevent) |

### Function does

- Copies as many bytes as the buffer holds, handles them with `libp2p_conn_process`, and repeats until all are taken.
- Closes the connection when the buffer is full and nothing in it can be handled.
- Does nothing for a stale handle, a QUIC connection, or a connection that is not live.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_on_received`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `event`.

## Function `libp2p_conn_live`

Reports whether a connection is upgrading or open. [Executable model and proof](../models/conn-live.md)

### Signature

```
libp2p_conn_live(phase, live) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `phase` | input | Pointer to an independently readable, 8-byte-aligned unsigned little-endian word |
| `live` | output | Pointer to a writable, 8-byte-aligned unsigned little-endian word |

The original callers zero-extend the connection slot’s 32-bit phase into the input word. All unsigned 64-bit input values are accepted. The output word is disjoint from the input, executable code and return frame.

### Function does

- Writes a full word of 1 for SECURITY (3), NOISE (4), MUXER (5) or OPEN (6) and 0 for every other value.
- Returns status 0. Every call preserves the input and ABI-preserved state and finishes without external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RV64.
- Concurrent writes by ordinary peer steps are permitted outside the input, output, code and return frame, subject to the machine model’s ownership assumptions.

### ABI

- Role: L0.
- Symbol: `libp2p_conn_live`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with status in the ordinary integer return register.
- Argument order: `phase`, `live`.

## Function `libp2p_conn_process`

Handles what the receive buffer holds.

### Signature

```
libp2p_conn_process(conn)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | [`Connection`](connections.md#type-connection) slot |

### Function does

- SECURITY: multistream messages, with `libp2p_conn_ms`.
- NOISE: handshake messages, each with a 2-byte length, with `libp2p_noise_message`; after the last, phase MUXER, and the dialer proposes a muxer. If the complete proposal does not fit, the dialer takes the handshake failure path.
- MUXER and OPEN: transport messages, opened with `libp2p_noise_open` and passed to `libp2p_conn_plain`.
- Moves the bytes of an unfinished message to the front.
- Closes the connection when a message fails: HANDSHAKE in the upgrade, CLOSED when open, PEER_ID when a dial reached another peer.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_conn_process`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `conn`.

## Function `libp2p_conn_plain`

Hands the plaintext of a transport message on.

### Signature

```
libp2p_conn_plain(conn, p, n)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | [`Connection`](connections.md#type-connection) slot |
| `p` | input | n bytes |
| `n` | input | u64 |

### Function does

- MUXER: multistream messages, with `libp2p_conn_ms`.
- OPEN: muxer frames, with `libp2p_mux_feed`.
- Closes the connection with HANDSHAKE when the multistream bytes are bad.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_conn_plain`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `conn`, `p`, `n`.

## Function `libp2p_conn_propose_muxer`

Queues the dialer's multistream header and first muxer.

### Signature

```
libp2p_conn_propose_muxer(conn, proposals, muxers) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | One 1,680-byte [Connection](#type-connection) slot |
| `proposals` | input | Two 40-byte records with the framed header and protocol name |
| `muxers` | input | Eight-byte muxer configuration word |

### Returns

- Returns zero after queueing the complete proposal.
- Returns `LIBP2P_BUFFER_TOO_SMALL` (1) without changing any connection byte when fewer than 34 bytes remain.

### Caller must

- Pass separate eight-byte-aligned buffers and an established Noise transport.
- Supply a valid connection with at most 768 queued bytes.
- Supply the exact two proposal literals checked in the linked caller. Each starts with the framed multistream header. The first contains the framed yamux name and the second contains the framed mplex name.

### Function does

- Appends the header and `/yamux/1.0.0` if the low muxer bit is set and `CF_MPLEX_TRIED` is clear.
- Otherwise appends the header and `/mplex/6.7.0` and sets `CF_MPLEX_TRIED`.
- Sets `CF_SENT_HEADER` on success.

### Function never

- Queues a partial frame, changes the raw prefix length, or makes an OS call.

### Effects

- On success, updates the flags, adds 34 to the queued count and writes exactly 34 payload bytes starting at the old end.

### Limits

- Executes at most 260 instructions. The x86-64 return address occupies eight bytes. No private stack is needed.

### ABI

- Role: L0.
- Local core symbol `libp2p_conn_propose_muxer`.
- Takes pointers in signature order using the core ABI.

### Reference

- The [proposal reference](../../lean/Reference/ConnProposeMuxer.lean) uses [multistream framing](../../lean/Reference/MsPut.lean) with the [pinned EthLib encoder](../../lean/Imports/ethlib/README.md).
- The [requirements](../../lean/Requirements/ConnProposeMuxer.lean) specify transport state and available space.

### Proofs

- `equal` covers the transition, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/conn-propose-muxer.md).
- [Reference vectors](../../verification/conn-propose-muxer/ReferenceVectors.lean) and [direct vectors](../../verification/conn-propose-muxer/vectors.c) cover 18,456 cases.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ConnProposeMuxer.ARM64.equal`](../../lean/Proofs/ConnProposeMuxerARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnProposeMuxerARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ConnProposeMuxer.X86_64.equal`](../../lean/Proofs/ConnProposeMuxerX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnProposeMuxerX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ConnProposeMuxer.RISCV64.equal`](../../lean/Proofs/ConnProposeMuxerRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ConnProposeMuxerRISCV64Equal.lean) | Linux |

## Function `libp2p_conn_ms`

Handles one multistream message before or after Noise.

### Signature

```
libp2p_conn_ms(conn)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | [`Connection`](connections.md#type-connection) slot |

### Function does

- Takes the header "/multistream/1.0.0" first, and answers it when ours is not sent yet.
- Listener: selects "/noise" before Noise; after it, "/yamux/1.0.0" or "/mplex/6.7.0" when on in the config, by echoing it; answers "na" to anything else.
- Dialer: takes the echo of its proposal; after "na" to yamux, proposes mplex when it is on.
- Starts Noise after "/noise"; opens the connection after the muxer.
- Closes the connection with HANDSHAKE when the header is wrong or the dialer gets an answer it cannot use.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_conn_ms`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `conn`.

## Function `libp2p_conn_opened`

Opens a connection whose muxer is chosen.

### Signature

```
libp2p_conn_opened(conn)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | [`Connection`](connections.md#type-connection) slot |

### Function does

- Sets phase OPEN and the first stream ID of this side: yamux 1 for the dialer and 2 for the listener; mplex 0.
- Binds the connection to its peer with `libp2p_peer_bind`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_conn_opened`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `conn`.

## Function `libp2p_peer_find`

Finds the first connected or retained peer with an exact ID match.

### Signature

```
libp2p_peer_find(state, id, length, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Well-formed initialized [State](node.md#type-state) |
| `id` | input | 48-byte peer ID buffer |
| `length` | input | Little-endian u64 length of the ID prefix, at most 48 |
| `offset` | output | Little-endian u64 state-relative peer offset, or zero |

### Returns

- Status zero for every valid invocation. The output word holds the first matching offset or zero.

### Caller must

- Provide the initialized state, a readable 48-byte query, its length word and a separate writable output word. Establish each accessible extent independently and satisfy the alignment and capacity limits below.
- Keep the inputs stable and lend the stack and output exclusively until return. Treat the ID prefixes, lengths, occupancy, lookup result and buffer placement as public. Keep secrets out of the choice and timing of queries and the use of results.

### Function does

- Reads the peer table offset and count at state bytes 1328 and 1336.
- Visits 184-byte slots in increasing index order and skips free slots. For an occupied slot, compares the ID at byte 24 and its length at byte 16 with the query. Both lengths and every byte of the declared prefix must match.
- Writes the first matching slot's offset and returns status zero. Writes zero and returns status zero if no slot matches.

### Function never

- Changes state or the query, reads the previous output value, or makes an OS call.

### Effects

- Writes one word to the output and uses private call frames. Releases all borrows on return and retains no pointers or pending operations.

### Limits

- All four buffers start on an 8-byte boundary. The output's entire extent is disjoint from the inputs, code and the call stack. The query may borrow the connection's existing ID and length fields within State.
- The aligned peer table begins at or after the 2008-byte State header, contains at most 65535 entries and fits within the caller's independently supplied readable State extent. Occupied records have ID lengths at most 48. All extent and address calculations fit without wrapping.
- The searched fields and query are public and stable during the call. Finite peer steps may write disjoint memory outside the call's owned regions and code.
- Stack of its own: 160 bytes on x86-64 including the return address, 160 bytes on ARM64, and 176 bytes on RISC-V.
- Including both comparison calls, the stack bounds are 184 bytes on x86-64, 176 on ARM64 and 192 on RISC-V. For `n` slots the modeled instruction bounds are `497n + 27`, `395n + 25` and `490n + 40` respectively.

### ABI

- Role: L0.
- Symbol: `libp2p_peer_find`, local to its object.
- Convention: core ABI in ARCHITECTURE.md section 6. Argument order: `state`, `id`, `length`, `offset`. The integer result register carries status.

### Reference

- [First qualifying slot](../../lean/Reference/PeerFind.lean) using [EthLib byte prefixes](../models/peer-find.md).

### Proofs

- `equal` establishes lookup and status, preserved inputs, ABI, bounded memory and execution, both comparison calls, permitted interleavings, public traces and absence of OS effects. The expected statements are [ARM64](../../lean/Requirements/PeerFindARM64Equal.lean), [x86-64](../../lean/Requirements/PeerFindX86_64Equal.lean) and [RISC-V](../../lean/Requirements/PeerFindRISCV64Equal.lean).

## Function `libp2p_id_less`

Orders two public peer IDs as unsigned byte strings.

### Signature

```
libp2p_id_less(a, alen, b, blen, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | `*const byte`, at least the length recorded in `alen` |
| `alen` | input | `*const u64`, little-endian byte count from 0 through 48 |
| `b` | input | `*const byte`, at least the length recorded in `blen` |
| `blen` | input | `*const u64`, little-endian byte count from 0 through 48 |
| `result` | output | `*mut u64`, little-endian result |

### Returns

- Status `0` for all valid calls. The result is `1` if `a` sorts first and `0` otherwise.

### Caller must

- Align all buffers to 8 bytes. Establish the two accessible byte extents independently of their length words and provide a disjoint writable result word.
- Supply public peer IDs, their public lengths and buffer placement. Both IDs are derived from public keys and used as public peer identities in the authenticated connection. The caller may disclose the ordering result and observation of the first unequal byte position or prefix end. Keep private keys and other secret data outside these arguments and out of decisions about preparing or invoking this comparison.

### Function does

- Compares paired bytes in order, using unsigned values. At the first unequal pair the smaller byte sorts first. If all paired bytes match, the shorter string sorts first. Equal strings, including two empty strings, produce zero.

### Effects

- Writes one result word. Reads may stop at the first unequal pair. No OS calls, pointer retention or changes to inputs.

### Limits

- Reads at most 48 bytes from each input. Uses 8 bytes of stack on x86-64 for the return address and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_id_less`, local to its object.
- Convention: core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `a`, `alen`, `b`, `blen`, `result`.

### Reference

- [Independent lexical ordering](../../lean/Reference/IdLess.lean).
- [Pinned peer ID capacities and caller data](https://github.com/bitminetech/asm-libp2p/blob/a353e16a8b6b52c243471adb680ffd6a3f5f65c1/include/state.inc).

### Implementation evidence

- Strict linked instruction refinements for [ARM64](../../lean/Proofs/IdLessARM64Equal.lean), [x86-64](../../lean/Proofs/IdLessX86_64Equal.lean), and [RISC-V](../../lean/Proofs/IdLessRISCV64Equal.lean).
- [Linked `libp2p_peer_bind` frame and duplicate-reject edge](../../verification/id-less/check-linked.py).
- [Direct vectors](../../verification/id-less/vectors.c) and [per-target runtime receipts](../../.github/workflows/id-less-equal.yml).

## Function `libp2p_peer_conns`

Counts the open connections bound to a peer, including secondary connections.

### Signature

```
libp2p_peer_conns(state, peer_index, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Readable initialized [State](node.md#type-state) |
| `peer_index` | input | Aligned 8-byte buffer containing the little-endian u64 peer index |
| `count` | output | Aligned 8-byte buffer for the little-endian u64 count |

### Function does

- Reads the connection-table offset and slot count from State.
- Visits every slot in table order. Each slot contributes one when its u32 phase equals OPEN and its u64 peer index equals the supplied index.
- Writes the total and returns status zero. An empty table writes zero.

### Limits

- The readable State contains its header and complete aligned connection table, with at most 65,536 slots. Input storage remains stable during the call, and the output buffer is disjoint from input storage.
- The table size, phases, and peer indices determine the instruction and memory-access trace and are public for this function.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_peer_conns`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `peer_index`, `count`. The integer result register carries status.

## Function `libp2p_peer_other`

Finds the first open connection of a peer in slot order, excluding the current connection.

### Signature

```
libp2p_peer_other(state, query) -> (status, offset)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Well-formed initialized [State](node.md#type-state) |
| `query` | input | Fixed 16-byte buffer of two little-endian u64 fields |
| `offset` | output | Little-endian u64 state-relative connection offset, or zero |

The query contains the peer slot index at byte 0 and the state-relative offset of the excluded connection at byte 8. The peer index names an existing peer slot, and the excluded offset names a record in the connection table. It need not be open or currently bound to that peer.

### Function does

- Reads the connection table offset and count at state bytes 1296 and 1304.
- Visits connection records in increasing index order. Skips the excluded record, then checks the little-endian u32 phase at byte 4 against OPEN (6). Reads the little-endian u64 peer field at byte 16 only for open, nonexcluded records.
- Stores the first matching record's state-relative offset and returns status zero. Stores zero and returns status zero if no record matches.

### Function never

- Changes state or the query, reads the previous output value, or makes an OS call.

### Limits

- Each buffer starts on an 8-byte boundary. The output's full eight bytes are disjoint from state, query, code and the return frame. The caller supplies the actual readable extent of initialized State independently of its encoded size field.
- The fixed State header occupies 2008 bytes. The aligned connection table starts at or beyond that header. The initialized table has at most 65536 records, with stride 1680. The entire table fits in its own part within the independently accessible State extent. The end address and all record and field calculations fit without wrapping.
- The query, table header and searched record fields are public. They remain stable throughout the call. Peer threads may take finitely many lawful steps between instructions using disjoint memory that excludes the call's owned regions and code.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_peer_other`, local to its object.
- Convention: core ABI in ARCHITECTURE.md section 6. Argument order: `state`, `query`, `offset`. The integer return register carries status.

## Function `libp2p_peer_bind`

Binds an open connection to the peer the handshake proved.

### Signature

```
libp2p_peer_bind(conn)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | [`Connection`](connections.md#type-connection) slot |

### Function does

- Closes with PEER_ID a dial that reached another peer than it named, or a connection to ourselves.
- With an open connection to the peer already: when each side dialled one, the connection dialled by the peer with the smaller ID stays and the other closes with DUPLICATE, with its secondary connections.
- When the peer dialled again, the new connection becomes a secondary one, up to `LIBP2P_PEER_CONNS`; past that, or when we dialled again, it closes with DUPLICATE.
- Brings back a retained peer with its score, or takes a peer slot, freeing the retained peer whose score ends first when none is free; closes with LIMIT when no slot can be had.
- Gives PEER_CONNECTED with the transport of the connection, and opens our gossipsub stream with `libp2p_gossip_peer_up`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_peer_bind`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `conn`.

## Function `libp2p_peer_evict`

Frees the retained peer with the earliest score expiry.

### Signature

```
libp2p_peer_evict(shape, rows, peers, released) -> status
```

### Arguments

- `shape` points to two little-endian u64 inputs. The first gives the number of u64 words in one topic row and the second gives the peer capacity.
- `rows` and `peers` point to exclusive state buffers. Each peer has one topic row at the same index.
- `released` points to a writable u64 output.

### Returns

- Status zero. The output is the one-based index of the released slot, or zero if no slot qualifies.

### Caller must

- Supply 8-byte aligned, disjoint buffers and keep them live for the call. The shape occupies 16 bytes and the output occupies 8 bytes.
- Establish the table extents independently. For capacity `n` from 0 through 65,535 and topic capacity `t` from 1 through 4,096, supply `8*t` words per row, `64*t*n` row bytes and `184*n` peer bytes.
- Permit reads of each state and expiry, writes of the selected state and row, and exclusive use of the call frame. Treat the addresses, dimensions, states and expiries as public.
- Establish the [machine and ownership conditions](../models/peer-evict.md).

### Function does

- Scans for state 2 and takes the least unsigned u64 expiry, including the maximum u64. Equal expiries select the lowest slot index.
- On a hit, calls [peer release](#function-libp2p_peer_release) once to clear the selected state and the whole corresponding topic row. A miss preserves both tables.

### Function never

- Changes any generation, peer payload or other row.
- Issues an OS operation, queues work, retains a pointer or reads the initial output.

### Effects

- Writes the result and the selected state described above. All accesses finish before return.

### Limits

- At most `13*n + 6*(8*t) + 32` modeled instructions including peer release.
- Stack use including the nested call is at most 24 bytes on x86-64 including both return addresses, and 16 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Local helper using the Section 6 core ABI with four buffer pointers in signature order.

### Reference

- The [Lean reference](../../lean/Reference/PeerEvict.lean) follows the [pinned eviction rule](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/connections.md#function-libp2p_peer_evict) and [peer layout](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/include/state.inc). The lowest-index tie rule preserves the original forward scan.

### Proofs

- `equal` covers selection, return status, output, state writes, nested call, machine frame, memory access, termination and disclosure under the [model assumptions](../models/peer-evict.md).
- [Lean](../../verification/peer-evict/ReferenceVectors.lean) and [direct](../../verification/peer-evict/vectors.c) vectors exercise full-width expiries, ties, misses, mixed states, empty tables and both capacity limits.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.PeerEvict.ARM64.equal`](../../lean/Proofs/PeerEvictARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerEvictARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerEvict.X86_64.equal`](../../lean/Proofs/PeerEvictX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerEvictX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerEvict.RISCV64.equal`](../../lean/Proofs/PeerEvictRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerEvictRISCV64Equal.lean) | Linux |

## Function `libp2p_peer_release`

Frees a peer slot and clears the peer's topic entries.

### Signature

```
libp2p_peer_release(words, row, peer) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `words` | input | One little-endian u64 holding eight times the configured topic count |
| `row` | state | The peer's fixed region of 64 bytes per topic slot |
| `peer` | state | One 184-byte [Peer](#type-peer) slot |

### Returns

- Status 0 after releasing the slot.

### Caller must

- Pass three disjoint, 8-byte aligned regions and keep the input readable and unchanged throughout the call.
- Supply the matching peer and topic row with exclusive write access. Row zero begins at the peer-topic table base. Row `i` begins `i * 64 * max_topics` bytes from that base.
- Treat the topic count, buffer addresses and release operation as public. Keep peer and topic contents private and control invocation timing and publication of the new state.
- Use the validated configuration with 1 to 4,096 topic slots and keep the writable regions separate from code, the return address and the return slot.

### Function does

- Stores `PS_FREE` in the four-byte state field at offset 4.
- Clears all 64 bytes of every entry in the row, including unused fields.

### Function never

- Changes the generation or any peer byte outside offsets 4 through 7.
- Calls another function, allocates memory or accesses the OS.

### Effects

- Writes the state field, then clears the row in ascending eight-byte stores. The caller controls publication of the released slot.

### Limits

- At most 32,768 words. For `n` words the instruction count is `6*n + 7` on ARM64 and x86-64 and `5*n + 6` on RISC-V.
- Only the x86-64 return address uses stack space, eight bytes.

### ABI

- Role: L0.
- Local symbol `libp2p_peer_release` uses the Section 6 core ABI. Argument order is `words`, `row`, `peer`.

### Reference

- The [Lean reference](../../lean/Reference/PeerRelease.lean) implements the pinned [release requirements](https://github.com/bitminetech/asm-libp2p/blob/0dfa79588c64af34e1bbced57eb9b69db4d145a1/docs/reference/connections.md#function-libp2p_peer_release), [configuration limits](https://github.com/bitminetech/asm-libp2p/blob/0dfa79588c64af34e1bbced57eb9b69db4d145a1/docs/reference/node.md#type-config) and [peer and topic layout](https://github.com/bitminetech/asm-libp2p/blob/0dfa79588c64af34e1bbced57eb9b69db4d145a1/include/state.inc).

### Proofs

- `equal` covers the exact state update, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/peer-release.md).
- [Reference vectors](../../verification/peer-release/ReferenceVectors.lean) check the ordered writes at every topic count from 1 through 4,096. [Direct vectors](../../verification/peer-release/vectors.c) check the full row, peer, input and guard words at each count.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.PeerRelease.ARM64.equal`](../../lean/Proofs/PeerReleaseARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerReleaseARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerRelease.X86_64.equal`](../../lean/Proofs/PeerReleaseX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerReleaseX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerRelease.RISCV64.equal`](../../lean/Proofs/PeerReleaseRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerReleaseRISCV64Equal.lean) | Linux |

## Function `libp2p_peer_down`

Disconnects a peer after its last connection closes.

### Signature

```
libp2p_peer_down(state, request, actions) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Core state, including the peer, its topic cells and the promise table |
| `request` | input | Six little-endian u64 words giving the peer index, current time in milliseconds, topic count, first cell offset, first topic offset and peer offset |
| `actions` | state | Writable action list with a 24-byte header and space for the bytes already written |

### Returns

- Returns zero after cleanup, including when there is too little space for the notification.

### Caller must

- Supply three disjoint buffers aligned to eight bytes and separate private stack space. Keep the request stable and grant exclusive access to state and actions.
- Give offsets from the state base. Select the connected peer with the supplied index, an ID of at most 48 bytes and a row of 1 to 4,096 cells. Satisfy the [GossipSub departure conditions](gossipsub.md#function-libp2p_gossip_peer_down).
- Set the action header to the list extent in bytes, the offset 24 and a multiple of eight giving the bytes already written after the header.

### Function does

- Removes the peer from GossipSub. If at least 80 bytes remain, appends a PEER_DISCONNECTED record with the old handle, ID length, ID bytes and zero padding.
- Clears the connection and stream links. When scoring and retention are enabled, advances the generation modulo 2³² and sets the expiry to the current time plus the retention interval modulo 2⁶⁴. Otherwise frees the slot and clears the peer's row.

### Function never

- Allocates memory or makes an OS call.

### Effects

- Invalidates the old handle. Mesh departure scoring may set floating-point exception flags.

### Limits

- Including nested calls, needs 192 bytes of stack on ARM64 and x86-64 or 240 bytes on RISC-V. The x86-64 caller also supplies the eight-byte return address.
- Executes at most 61 local instructions on ARM64, 69 on x86-64 and 75 on RISC-V. The [model](../models/peer-down.md) gives separate bounds for the nested calls.

### ABI

- Role: L0.
- Local symbol `libp2p_peer_down` uses the section 6 core ABI with pointers to `state`, `request` and `actions` in that order.

### Reference

- The [Lean reference](../../lean/Reference/PeerDown.lean) specifies the notification, link removal and final peer state.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/peer-down.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.PeerDown.ARM64.equal`](../../lean/Proofs/PeerDownARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerDownARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerDown.X86_64.equal`](../../lean/Proofs/PeerDownX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerDownX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerDown.RISCV64.equal`](../../lean/Proofs/PeerDownRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerDownRISCV64Equal.lean) | Linux |

## Type `Connection`

One connection: TCP with its upgrade, Noise keys and muxer, or QUIC through asm-quic; and its streams.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `gen` | u32 | Generation of the slot |
| 4 | `phase` | u32 | PH_FREE, DIALING, ADOPTING, SECURITY, NOISE, MUXER, OPEN or CLOSING |
| 8 | `flags` | u64 | CF_ flags of include/state.inc |
| 16 | `peer` | u64 | Peer slot index once bound (P_CONN of the peer, or a secondary connection), else NONE |
| 24 | `tag` | u64 | The DIAL tag |
| 32 | `addr` | [`Address`](node.md#type-address) | The address of the socket |
| 64 | `deadline` | u64 | ms: the upgrade must finish by then |
| 72 | `exp_id_len` | u64 | The peer ID the dial expects, or length 0 |
| 80 | `exp_id` | 48 bytes | The peer ID the dial expects |
| 128 | `rx` | u64 | Heap offset of the receive buffer |
| 136 | `rx_len` | u64 | Bytes in the receive buffer |
| 144 | `inflight` | u64 | Bytes with the shell, not yet SENT |
| 152 | `out_len` | u64 | Bytes in the output buffer |
| 160 | `out` | 768 bytes | Bytes before the muxer: multistream and Noise handshake |
| 928 | `ns_h` | 32 bytes | Noise handshake hash |
| 960 | `ns_ck` | 32 bytes | Noise chaining key |
| 992 | `ns_k` | 32 bytes | Noise cipher key |
| 1024 | `ns_n` | u64 | Noise nonce |
| 1032 | `ns_hask` | u64 | 1 when the cipher key is set |
| 1040 | `ns_e` | 32 bytes | Our ephemeral private key |
| 1072 | `ns_epub` | 32 bytes | Our ephemeral public key |
| 1104 | `ns_re` | 32 bytes | The peer's ephemeral key |
| 1136 | `ns_rs` | 32 bytes | The peer's static key |
| 1168 | `tx_k` | 32 bytes | Send key |
| 1200 | `tx_n` | u64 | Send nonce |
| 1208 | `rx_k` | 32 bytes | Receive key |
| 1240 | `rx_n` | u64 | Receive nonce |
| 1248 | `ms_state` | u64 | Multistream before the muxer |
| 1256 | `ms_len` | u64 | Bytes of the multistream message held |
| 1264 | `ms_need` | u64 | Bytes of its varint length |
| 1272 | `ms_buf` | 160 bytes | The multistream message being read |
| 1432 | `mx_hdr` | 24 bytes | Muxer frame header being read |
| 1456 | `mx_hlen` | u64 | Header bytes read |
| 1464 | `mx_stream` | u64 | Stream slot of the current frame, or NONE |
| 1472 | `mx_remain` | u64 | Data bytes of the current frame still to come |
| 1480 | `mx_flags` | u64 | Type and flags of the current frame |
| 1488 | `mx_next_id` | u64 | The next stream ID this side opens |
| 1496 | `ping_count` | u64 | Yamux pings to answer |
| 1504 | `pings` | 4 u32 | Opaque values of yamux pings to answer |
| 1520 | `stream_head` | u64 | First stream slot of the connection |
| 1528 | `streams` | u64 | Streams of the connection |
| 1536 | `backlog` | u64 | Inbound streams not yet acknowledged |
| 1544 | `cursor` | u64 | The stream the drain starts at |
| 1552 | `ns_step` | u64 | Noise messages handled |
| 1560 | `rid_len` | u64 | The peer ID the handshake proved |
| 1568 | `rid` | 48 bytes | The peer ID the handshake proved |
| 1616 | `key_type` | u64 | The key type of the peer |
| 1624 | `out_raw` | u64 | The first C_OUT_RAW bytes of C_OUT go out unencrypted |
| 1632 | `rsts` | u64 | Resets to send for streams without a slot |
| 1640 | `rst_ids` | 6 u32 | Up to 6 u32: yamux stream IDs or mplex headers |
| 1664 | `quic` | u64 | QUIC: the asm-quic connection handle, or 0 before CONNECTED |
| 1672 | `qsock` | u64 | QUIC: the UDP socket ID |

### Rules

- A connection belongs to at most one peer: its first connection, or a secondary one.
- Bytes in `out` up to `out_raw` go out as they are; later ones go in Noise transport messages.
- A QUIC connection uses no receive buffer, Noise field, muxer field or `out` bytes: asm-quic does security and streams. It is open from the asm-quic CONNECTED action.


## Type `Peer`

One peer: its ID, connection, gossipsub streams and score.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `gen` | u32 | Generation of the slot |
| 4 | `state` | u32 | PS_FREE, PS_CONNECTED or PS_RETAINED |
| 8 | `conn` | u64 | Index of its first connection |
| 16 | `id_len` | u64 | Bytes of the peer ID |
| 24 | `id` | 48 bytes | The peer ID |
| 72 | `flags` | u64 | PF_OUTBOUND, PF_GOSSIP, PF_HELLO, PF_IDONTWANT, PF_EXT_SEEN, PF_EXT_GOT, PF_PARTIAL |
| 80 | `gs_out` | u64 | Index of our gossipsub stream to the peer, or NONE |
| 88 | `gs_in` | u64 | Index of the peer's gossipsub stream to us, or NONE |
| 96 | `ip` | 16 bytes | The IP address of its first connection |
| 112 | `ip_family` | u64 | 4 or 6 |
| 120 | `app_score` | f64 | P5, from APP_SCORE |
| 128 | `behaviour` | f64 | The P7 counter |
| 136 | `ihave_count` | u64 | IHAVE messages this heartbeat |
| 144 | `ihave_ids` | u64 | IDs asked for this heartbeat |
| 152 | `expire` | u64 | ms: a retained score ends then |
| 160 | `score` | f64 | The score at the last heartbeat |
| 168 | `dw_head` | u64 | The next entry of the IDONTWANT ring to write |
| 176 | `dw_count` | u64 | IDONTWANT messages this heartbeat |

### Rules

- A retained peer keeps its score counters and backoffs until `expire`; then its slot is free.
- Each connected peer has one first connection and up to `LIBP2P_PEER_CONNS` open connections in all.


## Type `AcceptedEvent`

The shell accepted a new inbound socket.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `token` | u64 | The native socket, as the shell knows it |
| 24 | `addr` | [`Address`](node.md#type-address) | The peer's address |

### Rules

- Kind `LIBP2P_EVENT_ACCEPTED`, size at least `LIBP2P_EV_ACCEPTED_SIZE`.
- The node answers it in the same step with ADOPT or REFUSE and the same token.


## Type `ConnectedEvent`

A dial connected.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `conn` | u64: a handle ([`Handle`](node.md#type-handle)) | The connection |

### Rules

- Kind `LIBP2P_EVENT_CONNECTED`, size at least `LIBP2P_EV_CONN_SIZE`.
- Answers a DIAL action with the same connection.


## Type `DialFailedEvent`

A dial did not connect.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `conn` | u64: a handle ([`Handle`](node.md#type-handle)) | The connection |
| 24 | `error` | u64 | The OS error number |

### Rules

- Kind `LIBP2P_EVENT_DIAL_FAILED`, size at least `LIBP2P_EV_CONN_SIZE`.
- Answers a DIAL action with the same connection.
- The node gives the DIAL_FAILED action to the application with the reason CONNECT.


## Type `SentEvent`

The shell wrote bytes of SEND actions.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `conn` | u64: a handle ([`Handle`](node.md#type-handle)) | The connection |
| 24 | `count` | u64 | Bytes written |

### Rules

- Kind `LIBP2P_EVENT_SENT`, size at least `LIBP2P_EV_CONN_SIZE`.
- Counts bytes of earlier SEND actions of the connection, in order.


## Type `ClosedEvent`

A socket closed.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `conn` | u64: a handle ([`Handle`](node.md#type-handle)) | The connection |
| 24 | `error` | u64 | The OS error number, or 0 |

### Rules

- Kind `LIBP2P_EVENT_CLOSED`, size at least `LIBP2P_EV_CONN_SIZE`.
- Answers a CLOSE action, or tells of a socket the peer or an error closed.
- A CLOSED for a handle that is no longer live does nothing.


## Type `ReceivedEvent`

Bytes the shell read from a socket.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `conn` | u64: a handle ([`Handle`](node.md#type-handle)) | The connection |
| 24 | `count` | u64 | Bytes, at most `LIBP2P_RECEIVE_MAX` |
| 32 | `data` | `count` bytes | The bytes, in the order they came |

### Rules

- Kind `LIBP2P_EVENT_RECEIVED`; the size covers the bytes, rounded up to a multiple of 8.


## Type `DialEvent`

The application asks for a connection.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `tag` | u64 | Any value: PEER_CONNECTED or DIAL_FAILED carries it back |
| 24 | `addr` | [`Address`](node.md#type-address) | Where to dial |
| 56 | `id_len` | u64 | Bytes of the expected peer ID, 0 to `LIBP2P_MAX_PEER_ID`; 0: any peer |
| 64 | `id` | 48 bytes | The expected peer ID |
| 112 | `transport` | u64 | `LIBP2P_TCP` or `LIBP2P_QUIC` |
| 120 | `socket` | u64 | QUIC: the UDP socket ID that `libp2p_shell_bind` gave |

### Rules

- Kind `LIBP2P_EVENT_DIAL`, size at least `LIBP2P_EV_DIAL_SIZE`.
- `LIBP2P_QUIC` needs QUIC on in the config.
- It ends in PEER_CONNECTED or in the DIAL_FAILED action, with the tag.
- A TCP dial that reaches another peer than it names fails with PEER_ID after Noise message 2; a QUIC dial fails with PEER_ID in the TLS handshake.


## Type `DisconnectEvent`

The application ends the connections of a peer.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `peer` | u64: a handle ([`Handle`](node.md#type-handle)) | The peer |

### Rules

- Kind `LIBP2P_EVENT_DISCONNECT`, size at least `LIBP2P_EV_PEER_SIZE`.
- It ends in PEER_DISCONNECTED; a stale handle does nothing.


## Type `DialAction`

The shell opens a TCP connection.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `conn` | u64: a handle ([`Handle`](node.md#type-handle)) | The connection |
| 24 | `addr` | [`Address`](node.md#type-address) | Where to connect |

### Rules

- Kind `LIBP2P_ACTION_DIAL`, size `LIBP2P_ACT_DIAL_SIZE`.
- The shell answers with CONNECTED or DIAL_FAILED for the connection.


## Type `AdoptAction`

The shell binds an accepted socket to a connection.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `token` | u64 | The token of ACCEPTED |
| 24 | `conn` | u64: a handle ([`Handle`](node.md#type-handle)) | The connection |

### Rules

- Kind `LIBP2P_ACTION_ADOPT`, size `LIBP2P_ACT_ADOPT_SIZE`.
- A token the shell no longer holds is ignored.


## Type `RefuseAction`

The shell closes an accepted socket.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `token` | u64 | The token of ACCEPTED |

### Rules

- Kind `LIBP2P_ACTION_REFUSE`, size `LIBP2P_ACT_REFUSE_SIZE`.


## Type `CloseAction`

The shell closes the socket of a connection.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `conn` | u64: a handle ([`Handle`](node.md#type-handle)) | The connection |

### Rules

- Kind `LIBP2P_ACTION_CLOSE`, size `LIBP2P_ACT_CLOSE_SIZE`.
- The shell answers with CLOSED, also when it holds no socket for the handle.


## Type `PeerConnectedAction`

A peer is connected: the handshake proved its ID.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `peer` | u64: a handle ([`Handle`](node.md#type-handle)) | The peer |
| 24 | `tag` | u64 | The tag of the dial, or 0 for an inbound connection |
| 32 | `direction` | u64 | `LIBP2P_INBOUND` or `LIBP2P_OUTBOUND` |
| 40 | `addr` | [`Address`](node.md#type-address) | The address of the connection |
| 72 | `id_len` | u64 | Bytes of the peer ID |
| 80 | `id` | 48 bytes | The peer ID |
| 128 | `transport` | u64 | `LIBP2P_TCP` or `LIBP2P_QUIC`: the transport of the connection |

### Rules

- Kind `LIBP2P_ACTION_PEER_CONNECTED`, size `LIBP2P_ACT_PC_SIZE`.
- Once for each peer until PEER_DISCONNECTED; a secondary connection gives none.


## Type `PeerDisconnectedAction`

A peer is gone: its last connection ended.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `peer` | u64: a handle ([`Handle`](node.md#type-handle)) | The peer |
| 24 | `id_len` | u64 | Bytes of the peer ID |
| 32 | `id` | 48 bytes | The peer ID |

### Rules

- Kind `LIBP2P_ACTION_PEER_DISCONNECTED`, size `LIBP2P_ACT_PD_SIZE`.
- The handle of the peer stops working.


## Type `DialFailedAction`

A dial the application asked for failed.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `tag` | u64 | The tag of the dial |
| 24 | `reason` | u64 | `LIBP2P_REASON_<NAME>` |

### Rules

- Kind `LIBP2P_ACTION_DIAL_FAILED`, size `LIBP2P_ACT_FAILED_SIZE`.
- Once for each failed dial.


## Test vectors

- The [negotiation vectors](https://github.com/bitminetech/asm-libp2p/blob/376b8c8542f7d50c0e70d426f38744ed1b751ae5/verification/ms-is/vectors.c) derive expected results from the record bounds and a bytewise comparison. The [Lean suite](https://github.com/bitminetech/asm-libp2p/blob/376b8c8542f7d50c0e70d426f38744ed1b751ae5/verification/ms-is/ReferenceVectors.lean) checks the reference on the same 10,582 cases, including malformed extents, every accepted length and each possible mismatch position.

- Scenarios of [tests/runner/runner.c](../../tests/runner/runner.c): yamux, mplex, fallback, mplex_first, no_muxer, peer_id, timeout, garbage, errors, simultaneous, limits, secondary.
- transport-interop of libp2p/test-plans ([tests/interop/](../../tests/interop/)): both directions with 16 implementations.
- The shell loop test ([tests/shell/loop.c](../../tests/shell/loop.c)) over 127.0.0.1 on every OS.

## Results

<!-- CI generates the tick table for each function here. -->

### `libp2p_ms_put`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_ms_put_proto`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_ms_take`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_ms_is`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn_new`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn_handle`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_conn_free`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn_out`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn_teardown`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn_send_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_accepted`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_dial`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_connected`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_dial_failed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_closed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_sent`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_disconnect`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_received`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn_live`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_conn_process`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn_plain`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn_propose_muxer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn_ms`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn_opened`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_peer_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_id_less`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_peer_conns`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_peer_other`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_peer_bind`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_peer_evict`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_peer_release`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_peer_down`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |
