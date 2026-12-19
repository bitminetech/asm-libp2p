# QUIC

QUIC connections through asm-quic.

## Contents

### Functions

- [`libp2p_quic_config`](#function-libp2p_quic_config): writes the asm-quic Config of the node.
- [`libp2p_peer_id_proto`](#function-libp2p_peer_id_proto): gives the peer ID of a PublicKey protobuf.
- [`libp2p_qroom`](#function-libp2p_qroom): gives the room of the event list for asm-quic.
- [`libp2p_qevent`](#function-libp2p_qevent): starts an event for asm-quic.
- [`libp2p_qclose`](#function-libp2p_qclose): asks asm-quic to close a connection.
- [`libp2p_qreset`](#function-libp2p_qreset): asks asm-quic to reset a stream.
- [`libp2p_qev_drop`](#function-libp2p_qev_drop): drops the events asm-quic took.
- [`libp2p_on_datagram`](#function-libp2p_on_datagram): hands a UDP datagram to asm-quic.
- [`libp2p_qconn_of`](#function-libp2p_qconn_of): finds the connection of an asm-quic handle.
- [`libp2p_qconn_bind`](#function-libp2p_qconn_bind): binds an asm-quic handle to a connection.
- [`libp2p_qstream_of`](#function-libp2p_qstream_of): finds the stream of an asm-quic handle.
- [`libp2p_qstream_bind`](#function-libp2p_qstream_bind): binds an asm-quic handle to a stream.
- [`libp2p_qreason`](#function-libp2p_qreason): maps a QUIC dial failure to a libp2p reason.
- [`libp2p_quic_need`](#function-libp2p_quic_need): gives the action room an asm-quic action may need.
- [`libp2p_quic_actions`](#function-libp2p_quic_actions): hands on the actions of the last quic_step.
- [`libp2p_quic_action`](#function-libp2p_quic_action): hands on one asm-quic action.
- [`libp2p_q_send`](#function-libp2p_q_send): turns an asm-quic SEND into a SEND_DATAGRAM action.
- [`libp2p_q_connected`](#function-libp2p_q_connected): opens a QUIC connection.
- [`libp2p_q_dial_failed`](#function-libp2p_q_dial_failed): ends a QUIC dial that failed.
- [`libp2p_q_closed`](#function-libp2p_q_closed): ends a QUIC connection.
- [`libp2p_q_opened`](#function-libp2p_q_opened): binds an asm-quic stream to a stream.
- [`libp2p_q_data`](#function-libp2p_q_data): hands stream bytes to their stream.
- [`libp2p_q_fin`](#function-libp2p_q_fin): marks the end of the peer's side of a stream.
- [`libp2p_q_reset`](#function-libp2p_q_reset): ends a stream the peer reset.
- [`libp2p_q_acked`](#function-libp2p_q_acked): counts acknowledged stream bytes.
- [`libp2p_quic_emit`](#function-libp2p_quic_emit): writes the asm-quic events of one stream.
- [`libp2p_quic_gather`](#function-libp2p_quic_gather): writes the asm-quic events of every QUIC connection.
- [`libp2p_quic_pump`](#function-libp2p_quic_pump): runs asm-quic for a step.

### Types

- [`DatagramEvent`](#type-datagramevent): a UDP datagram the shell received.
- [`SendDatagramAction`](#type-senddatagramaction): a UDP datagram for the shell to send.

### Constants

- `LIBP2P_TCP`, `LIBP2P_QUIC`: the transports of DIAL and PEER_CONNECTED.
- `LIBP2P_QUIC_ON`, `LIBP2P_QUIC_ACCEPT`: the bits of the `quic` field of the config.
- `LIBP2P_DATAGRAM_MAX`: bytes of one DATAGRAM event or SEND_DATAGRAM action, at most.
- `LIBP2P_QUIC_EVENTS`: bytes of the event list for asm-quic in the state.
- `LIBP2P_QUIC_ACTIONS`: bytes of the action list of asm-quic in the state.
- `LIBP2P_QUIC_WRITE`: bytes of one asm-quic STREAM_WRITE event, at most.

## Spec

- Document: [quic/README.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/quic/README.md) and [tls/tls.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/tls/tls.md), libp2p/specs at commit c750236; [peer-ids/peer-ids.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/peer-ids/peer-ids.md) for the peer ID of a host key.
- Section: the libp2p side of the `/quic-v1` transport. asm-quic (README Dependencies) does QUIC v1 and the TLS 1.3 handshake with the libp2p certificate, and gives connections and streams. This library runs multistream-select, identify and gossipsub on those streams as it runs them on yamux streams.
- The state holds the asm-quic state, the event list for asm-quic, the action list of its last `quic_step`, and two u32 maps: from asm-quic connection and stream slots to the slots of this library.

## Function `libp2p_quic_config`

Writes the asm-quic Config of a node from its config.

### Signature

```
libp2p_quic_config(config, dst) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | One 776-byte [Config](node.md#type-config) |
| `dst` | output | One 192-byte asm-quic Config |

### Returns

- Returns zero after writing the complete configuration.

### Caller must

- Supply separate eight-byte-aligned buffers and exclusive write access to the destination.
- Validate `quic_window` in the inclusive range from 65,536 to 1,073,741,824 bytes.
- Protect both buffers as private key material.

### Function does

- Writes the size, version, key type, private key, connection and stream limits and handshake timeout.
- Copies the QUIC heap, idle and keep-alive intervals, flow-control limits, stream count and sent limit.
- Uses bit one of `quic` for acceptance and adds 16,384 bytes to `quic_window` for one outstanding write.
- Clears the final five words including the seed, which `libp2p_init` fills later.

### Function never

- Makes an OS call, retains a pointer or branches on a key byte.

### Effects

- Overwrites the destination, including its private key field, and preserves the input.

### Limits

- Executes at most 50 instructions and uses no private stack. The x86-64 return address occupies eight bytes.

### ABI

- Role: L0.
- Local core symbol `libp2p_quic_config`.
- Takes pointers in signature order using the core ABI.

### Reference

- [Configuration mapping](../../lean/Reference/QuicConfig.lean) and [entry and outcome requirements](../../lean/Requirements/QuicConfig.lean).

### Proofs

- `equal` covers the mapping, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/quic-config.md).
- [Reference vectors](../../verification/quic-config/ReferenceVectors.lean) and [direct vectors](../../verification/quic-config/vectors.c) cover 2,560 cases.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.QuicConfig.ARM64.equal`](../../lean/Proofs/QuicConfigARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QuicConfigARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QuicConfig.X86_64.equal`](../../lean/Proofs/QuicConfigX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QuicConfigX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QuicConfig.RISCV64.equal`](../../lean/Proofs/QuicConfigRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QuicConfigRISCV64Equal.lean) | Linux |

## Function `libp2p_peer_id_proto`

Constructs the multihash of a serialized PublicKey.

### Signature

```
libp2p_peer_id_proto(key, id) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `key` | input | 152-byte ByteList with offset 24 and count 0 through 128 |
| `id` | output | 56-byte fixed record with six zero bytes, code byte, body length byte and 48 bytes for the body |

### Returns

- Returns status 0 for every admitted input.

### Caller must

- Supply separate 8-byte-aligned buffers disjoint from the private stack, code and constants. Keep the well-formed input readable and stable. Give the function exclusive write access to the output.
- Validate the serialized key separately. The encoding operation accepts arbitrary byte strings, including the empty string.
- Keep the record private until extracting its used bytes. Copy only the two bytes at offset 6 and the number of body bytes given at offset 7. The other bytes in the body field are unspecified.

### Function does

- For lengths through 42, writes code 0 and the input length followed by the serialized bytes.
- For larger keys, writes code 0x12 and length 32 followed by SHA-256 of exactly the used bytes.
- Sets the six leading bytes to zero. The contiguous peer ID starts at offset 6 and occupies the body length plus two bytes.

### Function never

- Changes the input, retains a pointer, hashes unused room, calls the OS or queues actions.

### Effects

- Writes the private output record and uses the stack. No work remains pending on return.

### Limits

- Including SHA-256, the call needs at most 528 stack bytes on x86-64 including the incoming return address, 432 on ARM64 and 496 on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_peer_id_proto`, local to its object.
- Convention: the core ABI for each ISA in ARCHITECTURE.md section 6.
- Argument order: `key`, `id`.

### Reference

- [PeerIdProto](../../lean/Reference/PeerIdProto.lean) encodes the multihash code and length with EthLib varints and uses EthLib SHA-256 above the inline limit.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/peer-id-proto.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.PeerIdProto.ARM64.equal`](../../lean/Proofs/PeerIdProtoARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerIdProtoARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerIdProto.X86_64.equal`](../../lean/Proofs/PeerIdProtoX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerIdProtoX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerIdProto.RISCV64.equal`](../../lean/Proofs/PeerIdProtoRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerIdProtoRISCV64Equal.lean) | Linux |

## Function does

- `n` at most 42: the identity multihash: 0x00, `n`, then the protobuf.
- Else the SHA-256 multihash: 0x12, 0x20, then `crypto_sha256` of the protobuf, from a ByteList on its own stack.
- Gives the length: `n` + 2, or 34.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 256 bytes on x86-64 (return address included), 256 bytes on ARM64, 272 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_peer_id_proto`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V). It returns the length, not a status.
- Argument order: `dst`, `proto`, `n`.

## Function `libp2p_qroom`

Reads the remaining ByteList capacity for events sent to asm-quic.

### Signature

```
libp2p_qroom(events, room) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `events` | input | Three-word ByteList header containing total size, payload offset and bytes in use |
| `room` | output | An 8-byte unsigned byte count |

### Returns

- `0` after writing the remaining capacity. A full list produces a zero byte count.

### Caller must

- Supply an accessible 24-byte header and a writable 8-byte result, both aligned to 8 bytes and disjoint from each other and the callee's stack.
- Keep both buffers exclusively available as declared for the duration of the call.
- In `libp2p_quic_emit`, borrow the header of the initialized QUIC event list from the serialized libp2p state. The initialized list starts its byte part at offset 24 and its aligned used count fits within the part.

### Function does

- Writes `max(0, size - offset - count)` using unsigned byte counts.
- On an initialized list, the result plus used bytes equals the capacity of its byte part.
- Reads only the three public header words. The previous result bytes have no effect.

### Function never

- Reads event payloads or changes the list.
- Retains either pointer, issues an external effect or calls another function.

### Limits

- Modeled instructions: 9 on x86-64, 10 on ARM64, and 13 on RISC-V.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_qroom`, local to its object.
- Convention: the core ABI for each ISA.
- Argument order: `events`, `room`.

### Reference

- [ByteList room and initialized event capacity](../../lean/Reference/QRoom.lean)

### Proofs

- `equal` checks the full ByteList reader image and the capacity invariant on the initialized QUIC event list. [Expected Lean statement](../../lean/Requirements/QRoom.lean)

## Function `libp2p_qevent`

Reserves an unpublished record at the end of the event ByteList for asm-quic.

### Signature

```
libp2p_qevent(events, request, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `events` | state | Initialized QUIC event ByteList with its part at byte 24 |
| `request` | input | Aligned pair of u64 words in kind, size order |

### Outputs

| Name | Type |
|---|---|
| `offset` | Aligned u64 byte offset from the start of `events` |

The request size is a multiple of 8 and at least 24. The kind is one of the
seven asm-quic event tags. The caller supplies a well-formed list header and
used prefix and finishes the reserved record before publishing that list.
The event layout is pinned by [asm-quic's event definitions](https://github.com/bitminetech/asm-quic/blob/d12ea4b467050a694ac9125ed1c2a88d9d97b041/include/quic.inc).
The caller supplies fixed sizes for DIAL (120), OPEN_STREAM, STREAM_RESET
and CLOSE (32), and STREAM_CLOSE (24). DATAGRAM and STREAM_WRITE use aligned
variable sizes with fixed fields of 64 and 32 bytes respectively.

### Transition

- If less than `size` bytes remain, return `BUFFER_TOO_SMALL` (1), with no writes.
- Otherwise place the record after the used bytes. Increase the used byte
  count by `size`, set the size and kind words, and zero the last 8 bytes.
  Leave the intervening room bytes intact. Write the record's offset and
  return 0.

### ABI

- Role: L0.
- Symbol: `libp2p_qevent`, local to its object.
- Convention: the core ABI and buffer disjointness rules in ARCHITECTURE.md
  section 6. Argument order is `events`, `request`, `offset`.
- Own stack use is the return address on x86-64 and zero bytes on ARM64 and
  RISC-V.

## Function `libp2p_qclose`

Queues an asm-quic CLOSE event with code zero.

### Signature

```
libp2p_qclose(events, conn) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `events` | input/output | Initialized outgoing QUIC event ByteList |
| `conn` | input | Aligned buffer containing the u64 asm-quic connection handle |

### Function does

- Returns 0 after appending a 32-byte record with four little-endian u64 words:
  record size 32, kind 7, connection handle, and code zero.
- Returns 1 when fewer than 32 bytes remain. The entire event list is preserved
  in that case. The input buffer is preserved on every return.

### Function never

- Makes an OS call.

### ABI

- Role: L0.
- Symbol: `libp2p_qclose`, local to its object.
- Convention: the core ABI and buffer disjointness rules in ARCHITECTURE.md
  section 6. Argument order is `events`, `conn`.
- Maximum stack use including the call and both return addresses is 56 bytes on
  x86-64, 64 bytes on ARM64, and 48 bytes on RISC-V.

## Function `libp2p_qreset`

Adds a STREAM_RESET event to the asm-quic event list.

### Signature

```
libp2p_qreset(events, stream) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `events` | state | 8-byte aligned asm-quic event list |
| `stream` | input | 8-byte aligned buffer containing the complete u64 stream handle |

### Function does

- Reserves 32 bytes through `libp2p_qevent`. On success it appends four u64 words for the size (32), kind (STREAM_RESET, 6), stream handle and code (0), increments the published byte count by 32 and returns status 0.
- Returns status 1 when fewer than 32 bytes remain and preserves the entire event list.
- Preserves the handle input.

### Function never

- Makes an OS call.

### Limits

- Stack: 80 bytes on x86-64 including return addresses, 64 bytes on ARM64, and 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_qreset`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `events`, `stream`.

## Function `libp2p_qev_drop`

Removes a prefix of the events queued for asm-quic.

### Signature

```
libp2p_qev_drop(events, accepted) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `events` | state | Aligned ByteList with a 24-byte header and 262,144 bytes of event capacity |
| `accepted` | input | Aligned little-endian u64 containing the number of events accepted by `quic_step` |

### Returns

Status `0` after removing the requested prefix, clamped to the event count.

### Caller must

- Provide two disjoint buffers, both aligned to eight bytes. The list's full
  allocation must be readable and writable, with a representable one-past-end
  address.
- Provide a well-formed event list with the fixed part offset of 24 bytes. Each
  record has an aligned size of at least 16 bytes and fits inside the used part.
- Hold exclusive access to the list throughout the call.

### Function does

- Traverses the first `accepted` events, stopping when the byte count is exhausted.
- Sets the used byte count to the size of the retained events.
- Moves the retained record bytes to the front in order, using the forward-safe
  within-buffer `libp2p_copy` mode.

### Function never

- Changes the size or part offset, the accepted count, or bytes outside the
  retained destination range and used byte count field.
- Transfers ownership, retains pointers, or makes OS calls.

### Effects

The accepted count, record sizes, list addresses, and used count are public.
Record payload bytes may be private. The function only discloses these bytes
by retaining them in the caller-owned event list.

### Limits

- At most 16,384 event headers are read.
- Own stack footprint, including the incoming return address on x86-64, is
  80 bytes on all three ISAs. The nested call adds an eight-byte return
  address on x86-64.

### Verification scope

The internal event list format and the prefix removal rule above define the
reference in `lean/Reference/QEvDrop.lean`. The proof follows the assembly
through `libp2p_copy` and back to the caller. The linked-image check also
checks the argument setup in `libp2p_quic_pump`. The caller remains responsible
for list validity and the count supplied by `quic_step`.

### Proof claims

The `equal` claim covers prefix removal, the complete nested copy, the
status, memory and register effects, the trace and the return to the caller.

- [Libp2p.QEvDrop.X86_64.equal](../../lean/Requirements/QEvDropX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.QEvDrop.ARM64.equal](../../lean/Requirements/QEvDropARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.QEvDrop.RISCV64.equal](../../lean/Requirements/QEvDropRISCV64Equal.lean) covers Linux.

### Test vectors

- The [DATAGRAM vectors](../../verification/on-datagram/vectors.c) and [Lean cases](../../verification/on-datagram/ReferenceVectors.lean) cover 5,280 combinations of record lengths from 16 to 65,600 bytes, offsets, existing records and available room. The direct test checks the entire list, source and guard words, including exact capacity and one-byte shortfalls.

- The [SEND vectors](../../verification/q-send/vectors.c) and [Lean cases](../../verification/q-send/ReferenceVectors.lean) cover 5,280 combinations of record lengths from 16 to 65,600 bytes, offsets, existing records and available room. The direct test checks the entire list, source and guard words, including exact capacity and one-byte shortfalls.

The [assembly vectors](../../verification/qev-drop/vectors.c) and
[reference vectors](../../verification/qev-drop/ReferenceVectors.lean)
cover empty and full lists, mixed event widths and counts beyond the end.

### ABI

- Role: L0.
- Symbol: `libp2p_qev_drop`, local to its object.
- Convention: the core ABI for each ISA in ARCHITECTURE.md section 6.
- Argument order: `events`, `accepted`.

## Function `libp2p_on_datagram`

Appends an incoming UDP datagram to the asm-quic event list.

### Signature

```
libp2p_on_datagram(events, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `events` | state | QUIC event byte list with size, offset and used byte count |
| `event` | input | One validated [DatagramEvent](#type-datagramevent) |

### Returns

- Returns 0 after appending the entire record.
- Returns `LIBP2P_BUFFER_TOO_SMALL` (1) exactly when the unused room is smaller than the record size.

### Caller must

- Supply ordinary, independently bounded, nonoverlapping buffers aligned to 8 bytes and separated from the return path and code. The list has its true extent in the first word, aligned offset at least 24 and aligned used count within its part.
- Validate the record kind, size and fields before dispatch. Its size covers the 64-byte fixed fields, payload and initialized padding through the next 8-byte boundary. The copy proof also covers arbitrary word contents and shorter records down to the 16-byte header.
- Keep both buffers live, serialize list access and keep pending OS accesses and concurrent writes disjoint. The caller owns the event queue. Check room before accepting the event and retain it for retry if capacity is insufficient.
- Treat addresses, sizes and list positions as public. Protect the copied bytes, padding, volatile registers and returned list under the caller’s disclosure policy. Prepare inputs and schedule calls independently of secrets.

### Function does

- Tests the remaining capacity before writing. On success, increments the used count by the input size and writes that size, kind 1 and every following input word, including the socket, address, count, datagram and padding.
- Preserves all other bytes and leaves the entire list unchanged on failure.

### Function never

- Modifies the input, calls another function, dispatches the datagram or transfers ownership.

### Effects

- No OS effects or external commit. The surrounding step controls when asm-quic receives the pending event and when the input is acknowledged.

### Limits

- For size `16 + 8*n`, that many free bytes suffice. The instruction bound is `19 + 6*n` on x86-64 and ARM64 and `17 + 7*n` on RISC-V. No scratch or local frame is used. The x86-64 return slot takes 8 bytes.
- Under the pinned instruction timing models, the trace depends on public layout and capacity. These models exclude cache and other physical timing channels.

### ABI

- Role: L0.
- Local symbol `libp2p_on_datagram` uses the core ABI in section 6 on all supported OSes. Pointers arrive in RDI and RSI, X0 and X1, or a0 and a1. The unsigned status returns in RAX, X0 or a0 respectively.

### Reference

- The [Lean reference](../../lean/Reference/OnDatagram.lean) models the packed record append from the [pinned DATAGRAM requirements](https://github.com/bitminetech/asm-libp2p/blob/b27e7fde2d828b0efc9ad8b7786fcc2727a57310/docs/reference/quic.md#function-libp2p_on_datagram). This internal translation preserves the payload representation used by [asm-quic](https://github.com/bitminetech/asm-quic/blob/d12ea4b467050a694ac9125ed1c2a88d9d97b041/include/quic.inc).

### Proofs

- The `equal` statements for [ARM64](../../lean/Requirements/OnDatagramARM64Equal.lean) and [x86-64](../../lean/Requirements/OnDatagramX86_64Equal.lean) cover Linux, Windows and macOS. The [RISC-V statement](../../lean/Requirements/OnDatagramRISCV64Equal.lean) covers Linux. They specify the exact memory update, status, frame, access bounds, return, interleavings, disclosure, timing and effects.
- The [linked checker](../../verification/on-datagram/check-linked.py) uses LLVM symbol, section and instruction extraction and the macOS link map to check the leaf, event-kind guard, arguments, encoded call, continuation and direct vector entry. The loader must preserve these bytes, targets and return mappings. The RISC-V ordinary RAM profile requires unmasked accesses, compressed instructions, no landing-pad enforcement and a four-byte fetch window through the last instruction, including two bytes after the image. The caller and environment establish the entry conditions.

## Function `libp2p_qconn_of`

Finds the live QUIC connection for an asm-quic connection handle.

### Signature

```
libp2p_qconn_of(state, handle, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | Input | Initialized [State](node.md#type-state) including connection slots and the QUIC connection map |
| `handle` | Input | u64 asm-quic connection handle |
| `result` | Output | u64 State-relative byte offset of the matching connection, or zero |

### Returns

- `0` for every permitted call, including a lookup with no matching slot.

### Caller must

- Supply 8-byte aligned buffers. The result buffer is disjoint from both inputs, code and stack used by the callee.
- Supply initialized connection table geometry and the complete QUIC map. The table has 1680-byte slots and the connection map has one 4-byte entry per slot.

### Function does

- Bounds-checks the low 32 bits of the handle against the map count before reading the map and bounds-checks the u32 candidate row against the connection count before reading it.
- Stores the row offset when the row has a nonzero phase, its QUIC flag is set and its full u64 handle equals the input. Every other lookup writes zero.
- Only writes the eight result bytes. The handle, map indices, phases, flags and stored QUIC handles are public lookup metadata.

### Function never

- Makes an OS call.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return address and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_qconn_of`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `handle`, `result`.

### Reference

- [Lookup and slot bounds](../../lean/Reference/QConnOf.lean).
- [ARM64 `equal`](../../lean/Proofs/QConnOfARM64Equal.lean), [x86-64 `equal`](../../lean/Proofs/QConnOfX86_64Equal.lean) and [RISC-V `equal`](../../lean/Proofs/QConnOfRISCV64Equal.lean).
- [Pinned State layout](https://github.com/bitminetech/asm-libp2p/blob/3e5de0ae20bafc87a579166ddd62955d176c69d1/include/state.inc).

## Function `libp2p_qconn_bind`

Binds an asm-quic connection handle to a connection and records its index when the handle names an available map slot.

### Signature

```
libp2p_qconn_bind(state, binding) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | Initialized [State](node.md#type-state) with the QUIC connection map |
| `binding` | Input | 16-byte record with a u64 QUIC handle at byte 0 and a u64 state-relative connection-slot offset at byte 8 |

### Returns

- `0` for every permitted binding, including a handle whose low word lies outside the map.

### Caller must

- Supply disjoint buffers aligned to 8 bytes, with exclusive access to the State for this call.
- Supply the offset of an initialized connection slot inside the State. The connection table has 1680-byte slots and the QUIC connection map has one 4-byte entry per connection slot.

### Function does

- Stores the entire handle at byte 1664 in the selected connection slot.
- Writes the u32 connection index at the map slot named by the low 32 bits of the handle if that slot is within the map. Otherwise it leaves the map unchanged.
- Preserves every other byte and uses the same observations for calls with the same public slot addresses and low handle word.

### Function never

- Makes an OS call.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return address and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_qconn_bind`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `binding`.

### Reference

- [Binding and bounds](../../lean/Reference/QConnBind.lean).
- [Pinned State layout](https://github.com/bitminetech/asm-libp2p/blob/f3180b1cb7be320cd356d7e0695a59c726b021f0/include/state.inc).

## Function `libp2p_qstream_of`

Finds the live stream associated with an asm-quic stream handle.

### Signature

```
libp2p_qstream_of(state, input, output) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | pointer to the initialized State |
| `input` | input | pointer to one aligned u64 stream handle |
| `output` | output | pointer to one aligned u64 result offset |

### Function does

- Checks that the low 32 bits of the handle are within the stream count before reading the map entry.
- Checks that the zero-extended u32 map entry is within the stream count before reading the indexed record.
- Writes the record's State-relative byte offset when `S_USED` is nonzero and its full u64 `S_ID` equals the input handle.
- Writes zero when either bound fails, the record is unused, or the full handle differs.
- Returns status zero.

### Function never

- Makes an OS call.

### Limits

- Each stream record has a 368-byte stride.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_qstream_of`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `input`, `output`.

### Reference

- [Lookup and bounds](../../lean/Reference/QStreamOf.lean).
- [Pinned State layout](https://github.com/bitminetech/asm-libp2p/blob/3e5de0ae20bafc87a579166ddd62955d176c69d1/include/state.inc).

## Function `libp2p_qstream_bind`

Binds an asm-quic stream handle to a stream.

### Signature

```
libp2p_qstream_bind(state, input) -> status
Outputs: state
```

### Arguments

- `state` points to an aligned, writable initialized libp2p State.
- `input` points to an aligned, read-only 16-byte buffer. Its two little-endian
  u64 words hold the full asm-quic handle and the state-relative offset of an
  existing [`Stream`](streams.md#type-stream) slot, in that order.

### Returns

- Status `0`.

### Caller must

- Pass the offset of a record in the initialized stream table. Keep the input
  separate from State, the return frame and the executable image.
- Protect the input and the accessed State fields from concurrent writes. The
  handle, slot and geometry are public.

### Function does

- Writes the full handle to the stream ID.
- If the handle's low 32 bits are below `max_streams`, writes the slot's
  zero-based index to that entry of the stream map as a u32.
- Preserves the rest of State and makes no OS calls.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_qstream_bind`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `input`.

### Checked implementation

- [Reference, model and linked evidence](../models/qstream-bind.md).
- [ARM64 `equal`](../../lean/Proofs/QStreamBindARM64Equal.lean), [x86-64 `equal`](../../lean/Proofs/QStreamBindX86_64Equal.lean) and [RISC-V `equal`](../../lean/Proofs/QStreamBindRISCV64Equal.lean).

## Function `libp2p_qreason`

Translates the QUIC error carried by a DIAL_FAILED action into its libp2p reason.

### Signature

```
libp2p_qreason(input, reason) -> status
Outputs: reason
```

### Arguments

- `input` points to an aligned, read-only 8-byte little-endian QUIC error word.
- `reason` points to an aligned writable 8-byte little-endian libp2p reason word.

### Returns

- Status `0`.

### Caller must

- Keep both regions accessible, disjoint from one another and separate from code
  and the return frame for the duration of the call.
- Protect both regions from concurrent writes during the call. Other operations
  may access disjoint memory. The error, mapped reason and addresses are public.

### Function does

- PEER_ID maps to `LIBP2P_REASON_PEER_ID`.
- LIMIT maps to `LIBP2P_REASON_LIMIT`.
- HANDSHAKE_TIMEOUT maps to `LIBP2P_REASON_CONNECT`.
- Every other u64 maps to `LIBP2P_REASON_HANDSHAKE`.

### Function never

- Changes the input or makes a call.

### Limits

- The output occupies 8 bytes. The stack bound is 8 bytes on x86-64 including
  the return address and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_qreason`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `input`, `reason`.

### Proofs

- [Reference, model and linked evidence](../models/qreason.md).
- [ARM64 `equal`](../../lean/Proofs/QReasonARM64Equal.lean), [x86-64 `equal`](../../lean/Proofs/QReasonX86_64Equal.lean) and [RISC-V `equal`](../../lean/Proofs/QReasonRISCV64Equal.lean).

## Function `libp2p_quic_need`

Gives the action bytes that handling one asm-quic action may need.

### Signature

```
libp2p_quic_need(action, room_out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | an aligned, well-formed asm-quic action in the caller’s used action list |
| `room_out` | output | an aligned eight-byte unsigned little-endian word disjoint from the action list, code and return state |

### Function does

- SEND: its size.
- STREAM_DATA: 64 + 16 for each byte.
- CONNECTED, DIAL_FAILED and CLOSED: 16384, as for an event that can end a connection.
- WAKEUP: 0.
- STREAM_OPENED, STREAM_FIN, STREAM_RESET and STREAM_ACKED: 1024.
- Writes the room to `room_out` and returns status 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_quic_need`, local to its object.
- Convention: the pointer ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `action`, `room_out`.
- The caller derives the remaining readable extent from the used ByteList bytes minus `ST_QACT_DONE`. The asm-quic producer bounds used bytes by the capacity of the separately allocated list. The producer supplies eight-byte-aligned records, each wholly inside the used extent. The pinned action layout supplies the field offsets and the fixed or rounded payload lengths. [asm-quic action layout](https://github.com/bitminetech/asm-quic/blob/d12ea4b467050a694ac9125ed1c2a88d9d97b041/include/quic.inc#L97-L137).

## Function `libp2p_quic_actions`

Hands on the actions of the last `quic_step`, while the action room lasts.

### Signature

```
libp2p_quic_actions() -> done
```

### Function does

- Starts after the actions already handled, at `ST_QACT_DONE`.
- For each action, reads the room estimate from the aligned output word supplied to `libp2p_quic_need`. Stops when `libp2p_room` is below the estimate, otherwise calls `libp2p_quic_action`.
- All handled: empties the action list and gives 1.
- Room ran out: asks for a wakeup now and gives 0; the next step starts with the rest.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_quic_actions`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V). It returns 1 or 0, not a status.

## Function `libp2p_quic_action`

Hands one asm-quic action to the function of its kind.

### Signature

```
libp2p_quic_action(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | an asm-quic action |

### Function does

- SEND, CONNECTED, DIAL_FAILED, CLOSED, STREAM_OPENED, STREAM_DATA, STREAM_FIN, STREAM_RESET, STREAM_ACKED: a direct call to `libp2p_q_<kind>`.
- Before DIAL_FAILED, copies the connection tag and raw QUIC reason to a 16-byte private request. The dispatcher passes this request separately from writable state and actions.
- Before CLOSED, copies the connection handle from the action into a private input word and passes the state, actions and time explicitly.
- Before STREAM_OPENED and STREAM_FIN, copies the action to private stack storage so the input cannot overlap writable state.
- Before STREAM_RESET, snapshots the requested handle and each accessible lookup field. For a live row it also prepares the stream termination descriptor.
- WAKEUP: keeps its time, in microseconds, for `libp2p_quic_pump`.
- Skips any other kind.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 320 bytes on x86-64 (return address included), 320 bytes on ARM64, 336 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_quic_action`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `action`.

## Function `libp2p_q_send`

Appends a SEND_DATAGRAM action from an asm-quic SEND record.

### Signature

```
libp2p_q_send(actions, action) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `actions` | state | Action byte list with size, offset and used byte count |
| `action` | input | One complete asm-quic SEND record |

### Returns

- Returns 0 after appending the entire record.
- Returns `LIBP2P_BUFFER_TOO_SMALL` (1) exactly when the unused room is smaller than the record size.

### Caller must

- Supply ordinary, independently bounded, nonoverlapping buffers aligned to 8 bytes and separated from the return path and code. The list has its true extent in the first word, aligned offset at least 24 and aligned used count within its part.
- Validate the record kind, size and fields before dispatch. Its size covers the 64-byte fixed fields, payload and initialized padding through the next 8-byte boundary. The copy proof also covers arbitrary word contents and shorter records down to the 16-byte header.
- Keep both buffers live, serialize list access and keep pending OS accesses and concurrent writes disjoint. Only publish the provisional action after the enclosing step succeeds. The caller owns the queue and must reserve space before consuming the source action.
- Treat addresses, sizes and list positions as public. Protect the copied bytes, padding, volatile registers and returned list under the caller’s disclosure policy. Prepare inputs and schedule calls independently of secrets.

### Function does

- Tests the remaining capacity before writing. On success, increments the used count by the input size and writes that size, kind 23 and every following input word, including the socket, address, count, datagram and padding.
- Preserves all other bytes and leaves the entire list unchanged on failure.

### Function never

- Modifies the input, calls another function, dispatches the datagram or transfers ownership.

### Effects

- No OS effects or external commit. The shell handles delivery of a published [SendDatagramAction](#type-senddatagramaction).

### Limits

- For size `16 + 8*n`, that many free bytes suffice. The instruction bound is `19 + 6*n` on x86-64 and ARM64 and `17 + 7*n` on RISC-V. No scratch or local frame is used. The x86-64 return slot takes 8 bytes.
- Under the pinned instruction timing models, the trace depends on public layout and capacity. These models exclude cache and other physical timing channels.

### ABI

- Role: L0.
- Local symbol `libp2p_q_send` uses the core ABI in section 6 on all supported OSes. Pointers arrive in RDI and RSI, X0 and X1, or a0 and a1. The unsigned status returns in RAX, X0 or a0 respectively.

### Reference

- The [Lean reference](../../lean/Reference/QSend.lean) models the packed record append from the [pinned SEND requirements](https://github.com/bitminetech/asm-libp2p/blob/3d594b7e8957d9eb3dcb4d333a4c6f74e7c3df2a/docs/reference/quic.md#function-libp2p_q_send). This internal translation preserves the payload representation supplied by [asm-quic](https://github.com/bitminetech/asm-quic/blob/d12ea4b467050a694ac9125ed1c2a88d9d97b041/include/quic.inc).

### Proofs

- The `equal` statements for [ARM64](../../lean/Requirements/QSendARM64Equal.lean) and [x86-64](../../lean/Requirements/QSendX86_64Equal.lean) cover Linux, Windows and macOS. The [RISC-V statement](../../lean/Requirements/QSendRISCV64Equal.lean) covers Linux. They specify the exact memory update, status, frame, access bounds, return, interleavings, disclosure, timing and effects.
- The [linked checker](../../verification/q-send/check-linked.py) uses LLVM symbol, section and instruction extraction and the macOS link map to check the leaf, dispatcher guard, arguments, encoded call, continuation and direct vector entry. The loader must preserve these bytes, targets and return mappings. The RISC-V ordinary RAM profile requires unmasked accesses, compressed instructions, no landing-pad enforcement and a four-byte fetch window through the last instruction, including two bytes after the image. The caller and environment establish the entry conditions.

## Function `libp2p_q_connected`

Opens a connection when asm-quic finishes a QUIC handshake.

### Signature

```
libp2p_q_connected(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | an asm-quic CONNECTED action |

### Function does

- Tag nonzero, our dial: the tag is the connection handle; it must be a QUIC connection in the DIALING phase.
- Tag 0, the peer's dial: `libp2p_conn_new` with flags QUIC and inbound, then the address and the UDP socket ID of the action.
- Binds the asm-quic handle to the connection.
- Writes the peer ID of the host key protobuf (`libp2p_peer_id_proto`), then `libp2p_conn_opened`: the connection is open and bound to its peer, as after Noise and the muxer on TCP.
- No connection waits for it, or no slot is free: an asm-quic CLOSE.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_q_connected`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `action`.

## Function `libp2p_q_dial_failed`

Handles an unsuccessful outbound QUIC dial.

### Signature

```
libp2p_q_dial_failed(state, request, actions, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Writable node state with the connection table |
| `request` | input | Two little-endian u64 words holding the connection tag and raw QUIC reason |
| `actions` | state | Writable action list including its header |
| `now` | input | One little-endian u64 holding the current time |

### Returns

- Returns 0, including for a stale handle. If the action list fills, cleanup continues.

### Caller must

- Supply separate eight-byte-aligned buffers with valid extents and no address wraparound. Keep the inputs stable and provide exclusive access to state, actions and private stack storage.
- Supply a valid connection table and meet the connection, stream, peer, heap and action requirements of the [nested calls](../models/q-dial-failed.md).

### Function does

- Checks the index, generation and phase with `libp2p_conn`. A stale handle or a TCP connection leaves the buffers unchanged.
- For a matching QUIC connection in DIALING, translates the reason with `libp2p_qreason`, calls `libp2p_conn_teardown` and releases the slot with `libp2p_conn_free`.
- Leaves all other phases unchanged, including CLOSING.

### Function never

- Changes the request or time buffer, or makes an OS call.

### Limits

- Retires at most 36 local instructions on ARM64 and 35 on RISC-V and x86-64. The callees have separate bounds.
- Uses a 64-byte frame on ARM64 and RISC-V and 72 bytes on x86-64, plus the incoming return address on x86-64. The model reserves 3,072 additional bytes for nested calls.

### ABI

- Role: L0.
- The local symbol `libp2p_q_dial_failed` follows the core ABI in ARCHITECTURE.md section 6.
- Pass the buffer pointers in the order `state`, `request`, `actions`, `now`.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/q-dial-failed.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.QDialFailed.ARM64.equal`](../../lean/Proofs/QDialFailedARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QDialFailedARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QDialFailed.X86_64.equal`](../../lean/Proofs/QDialFailedX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QDialFailedX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QDialFailed.RISCV64.equal`](../../lean/Proofs/QDialFailedRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QDialFailedRISCV64Equal.lean) | Linux |

## Function `libp2p_q_closed`

Ends a QUIC connection after asm-quic reports CLOSED.

### Signature

```
libp2p_q_closed(state, handle, actions, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Writable node state with the connection table and QUIC handle map |
| `handle` | input | One little-endian u64 copied from the CLOSED action |
| `actions` | state | Writable action list including its header |
| `now` | input | One little-endian u64 holding the current time |

### Returns

- Returns 0, including for a stale handle. If the action list fills, cleanup continues.

### Caller must

- Supply separate eight-byte-aligned buffers with valid extents and no address wraparound. Keep the inputs stable and provide exclusive access to state, actions and private stack storage.
- Supply a valid QUIC map and meet the connection, stream, peer, heap and action requirements of the [nested calls](../models/q-closed.md).

### Function does

- Looks up the full handle using `libp2p_qconn_of`. A miss leaves the buffers unchanged.
- Calls `libp2p_conn_teardown` with `LIBP2P_REASON_CLOSED` for a matching connection outside the CLOSING phase.
- Calls `libp2p_conn_free` once for every match, including a connection already in CLOSING.

### Function never

- Changes the handle or time buffer, or makes an OS call.

### Limits

- Retires at most 28 local instructions on ARM64 and RISC-V and 27 on x86-64. The callees have separate bounds.
- Uses a 64-byte frame on ARM64 and RISC-V and 72 bytes on x86-64, plus the incoming return address on x86-64. The model reserves 3,072 additional bytes for nested calls.

### ABI

- Role: L0.
- Symbol: `libp2p_q_closed`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `handle`, `actions`, `now`.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/q-closed.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.QClosed.ARM64.equal`](../../lean/Proofs/QClosedARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QClosedARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QClosed.X86_64.equal`](../../lean/Proofs/QClosedX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QClosedX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QClosed.RISCV64.equal`](../../lean/Proofs/QClosedRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QClosedRISCV64Equal.lean) | Linux |

## Function `libp2p_q_opened`

Binds a stream that asm-quic opened to a stream slot.

### Signature

```
libp2p_q_opened(action, state, actions)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | a 40-byte copy of the asm-quic STREAM_OPENED action |
| `state` | input/output | the node state, including the QUIC event queue |
| `actions` | input/output | the application action buffer |

### Caller must

- Pass separate 8-byte aligned buffers. Keep the action stable and grant exclusive access to state, actions and the call stack.
- Supply consistent stream, connection, allocator and queue metadata. The dispatcher checks record framing.

### Function does

- Tag nonzero, our OPEN_STREAM: the tag is the stream handle; the stream must have ID 0 and belong to the QUIC connection of the action.
- Ours with an asm-quic handle: binds it. Ours with handle 0 (asm-quic had no stream): `libp2p_stream_abort` with `LIBP2P_REASON_LIMIT`.
- Tag 0, the peer's: its connection must be open; `libp2p_stream_new` as inbound, then binds the handle. multistream-select then runs on it as on yamux.
- If the stream is unwanted or allocation fails, request STREAM_RESET for a nonzero transport handle. A full queue drops the reset.

### Returns

- Status zero after handling or ignoring the action.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 128 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_q_opened`, local to its object.
- Convention: the pointer ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `action`, `state`, `actions`.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/q-opened.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.QOpened.ARM64.equal`](../../lean/Proofs/QOpenedARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QOpenedARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QOpened.X86_64.equal`](../../lean/Proofs/QOpenedX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QOpenedX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QOpened.RISCV64.equal`](../../lean/Proofs/QOpenedRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QOpenedRISCV64Equal.lean) | Linux |

## Function `libp2p_q_data`

Hands the bytes of an asm-quic stream to its stream.

### Signature

```
libp2p_q_data(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | an asm-quic STREAM_DATA action |

### Function does

- Finds the stream of the handle, then `libp2p_stream_data` with the bytes, as for a yamux DATA frame.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_q_data`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `action`.

## Function `libp2p_q_fin`

Marks that the peer closed its side of an asm-quic stream.

### Signature

```
libp2p_q_fin(state, actions, action) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized [State](node.md#type-state) with stream table and QUIC map |
| `actions` | state | Initialized action queue |
| `action` | input | A 24-byte asm-quic STREAM_FIN action with the stream ID at byte 16 |

### Returns

- Zero on success, including a missing, stale or already closed stream.
- `LIBP2P_BUFFER_TOO_SMALL` (1) when an EOF notification is required and fewer than 24 bytes are available. In that case both buffers stay unchanged.

### Caller must

- Supply distinct eight-byte-aligned buffers with exclusive access to both mutable buffers.
- Establish the stream geometry, map layout and action queue extent before dispatch. The map index and stream ID may be stale.

### Function does

- Checks the low 32 bits of the ID against the stream count, reads the mapped index and checks its range. It accepts only a live slot with a matching full ID.
- Applies the [remote FIN rules](streams.md#function-libp2p_stream_remote_fin) inline. An EOF event carries the local generation and mapped index.

### Function never

- Modifies the input, allocates memory or calls the OS.

### Effects

- Writes only the selected slot's flags and, for an EOF notification, the queue count and 24 appended bytes. Duplicate FINs and lookup misses have no effect.

### Limits

- Executes at most 60 instructions. Only the x86-64 return address uses stack space (eight bytes).

### ABI

- Role: L0.
- Local core symbol `libp2p_q_fin` takes three pointers in signature order.

### Reference

- The [FIN reference](../../lean/Reference/QFin.lean) composes [QUIC lookup](../../lean/Reference/QStreamOf.lean) and [remote FIN](../../lean/Reference/StreamRemoteFin.lean) using the repository stream and action layouts.
- The [requirements](../../lean/Requirements/QFin.lean) specify selection, handle packing and failure behavior.

### Proofs

- `equal` covers the transition, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/q-fin.md).
- [Reference vectors](../../verification/q-fin/ReferenceVectors.lean) and [direct vectors](../../verification/q-fin/vectors.c) cover 87,808 cases.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.QFin.ARM64.equal`](../../lean/Proofs/QFinARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QFinARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QFin.X86_64.equal`](../../lean/Proofs/QFinX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QFinX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QFin.RISCV64.equal`](../../lean/Proofs/QFinRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QFinRISCV64Equal.lean) | Linux |

## Function `libp2p_q_reset`

Ends a live stream after a peer reset.

### Signature

```
libp2p_q_reset(state, request, actions) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Node state including stream records, heap, QUIC map and event list |
| `request` | input | 216-byte snapshot described below |
| `actions` | state | Application action list |

### Caller must

- Supply separate, eight-byte aligned buffers. Keep both lists private during the call.
- Snapshot the requested u64 QUIC handle and its zero-extended low 32 bits at offsets 176 and 184. For an in-range key, place the mapped u32 index in the next u64. For an in-range index, supply the u32 live field in the next u64. For a live row, supply its u64 id at offset 208.
- For a matching row, put the [stream termination request](streams.md#function-libp2p_stream_kill) with reason `LIBP2P_REASON_CLOSED` in the first 176 bytes. Supply the initialized QUIC event list beyond the map with offset 24 and an aligned count within capacity.

### Function does

- Returns zero without changes for an out-of-range key or index, a dead row or a different id.
- For a match, appends a 32-byte STREAM_RESET event with the requested handle and code zero if it fits.
- Calls `libp2p_stream_kill` for a match even if the QUIC event list is full. Returns zero.

### Function never

- Makes an OS call or reads a snapshot field beyond the failed lookup stage.

### Effects

- Releases the selected stream and its allocations. May extend the QUIC event and application action lists. The caller publishes the lists.

### Limits

- Uses a 16-byte frame on each ISA including the x86-64 return address. The number of queued nodes bounds the release work.

### ABI

- Role: L0.
- Symbol: `libp2p_q_reset`, local to its object.
- Uses the section 6 core ABI with pointers in signature order.

### Reference

- The [reference](../../lean/Reference/QuicStreamReset.lean) uses the [QUIC lookup](../../lean/Reference/QStreamOf.lean), [reset event](../../lean/Reference/QReset.lean) and [termination](../../lean/Reference/StreamKill.lean) definitions.
- The [requirements](../../lean/Requirements/QuicStreamReset.lean) relate the dispatcher snapshot to the initialized state and specify both capacity outcomes.

### Proofs

- `equal` covers the transition, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/q-reset.md).
- [Reference vectors](../../verification/q-reset/ReferenceVectors.lean) and [direct vectors](../../verification/q-reset/vectors.c) cover 15,360 cases.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.QuicStreamReset.ARM64.equal`](../../lean/Proofs/QuicStreamResetARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QuicStreamResetARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QuicStreamReset.X86_64.equal`](../../lean/Proofs/QuicStreamResetX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QuicStreamResetX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QuicStreamReset.RISCV64.equal`](../../lean/Proofs/QuicStreamResetRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QuicStreamResetRISCV64Equal.lean) | Linux |

## Function `libp2p_q_acked`

Takes acknowledged bytes off the bytes in flight of a stream.

### Signature

```
libp2p_q_acked(ack, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ack` | input | 16 aligned bytes holding two little-endian u64 words, stream handle then acknowledged byte count |
| `state` | state | an aligned, well-formed State buffer with the QUIC stream map and stream table |

### Caller must

- Supply disjoint eight-byte aligned input and state regions. The stream table and map must be initialized and fit in State.
- Provide a private stack and exclusive write access to the selected in-flight counter. Keep the input and lookup fields stable during this call.
- Treat lookup metadata, addresses and the hit or miss as public. The count and flight values do not control the execution path.

### Function does

- Looks up the stream handle with `libp2p_qstream_of`.
- If the stream exists, writes `max(0, bytes_in_flight - acknowledged_count)` to its bytes-in-flight field. A miss leaves State untouched.
- Returns status 0 on either outcome. The later `libp2p_quic_emit` can write more of the queue.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_q_acked`, local to its object.
- Convention: the pointer ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ack`, `state`.
- The dispatcher copies both words from the validated 32-byte STREAM_ACKED record into its own stack input. This separates the input from the State buffer that contains the action list. [asm-quic action layout](https://github.com/bitminetech/asm-quic/blob/d12ea4b467050a694ac9125ed1c2a88d9d97b041/include/quic.inc#L125-L137).

### Reference

- [Acknowledgment accounting](../../lean/Reference/QAcked.lean) uses the initialized stream layout and [QUIC stream lookup](../../lean/Reference/QStreamOf.lean). See the [model and trust assumptions](../models/q-acked.md).

### Proofs

- The [ARM64](../../lean/Requirements/QAckedARM64Equal.lean), [x86-64](../../lean/Requirements/QAckedX86_64Equal.lean) and [RISC-V](../../lean/Requirements/QAckedRISCV64Equal.lean) statements cover `equal` for the fixed call displacement and `placement_equal` for each encodable placement, including the lookup, accounting write, caller frame, public trace and interleavings.

## Function `libp2p_quic_emit`

Appends asm-quic events for one stream of an open QUIC connection.

### Signature

```
libp2p_quic_emit(state, request, fullOut) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized State, including the stream, send queue, heap and event list |
| `request` | input | Two little-endian u64 words holding the connection handle and the stream slot's byte offset from the start of state |
| `fullOut` | output | One little-endian u64 word |

### Returns

- Status zero. The output word is 1 if an event needs more space, otherwise 0. A full event list preserves completed work. The caller can deliver those events and retry with more space.

### Caller must

- Supply disjoint, eight-byte-aligned buffers of the indicated sizes and exclusive use of state and the private call stack. The request must identify an open QUIC connection and one of its streams.
- Maintain valid slot, send queue, heap and event list layouts throughout the call. The event list may have no room left. See the [model assumptions](../models/quic-emit.md).

### Function does

- Give reset priority. Emit STREAM_RESET if the stream has a wire handle, then mark it dead. If the reset needs more room, leave it pending.
- For a new stream, emit OPEN_STREAM with the connection handle and stream tag. Wait for STREAM_OPENED to supply a missing wire handle.
- While the send window permits, append STREAM_WRITE records of at most 16,384 bytes from the queue, advancing the sent count and the bytes in flight. Release each fully consumed chunk.
- Once the queue is empty, emit STREAM_CLOSE for an outstanding close request. Mark the stream dead when both directions have closed.

### Function never

- Makes an OS call or retains a pointer to the request or output.

### Limits

- The local frame needs 128 bytes on ARM64, 128 bytes including the incoming return address on x86-64 and 144 bytes on RISC-V. Reserve another 64, 88 and 48 bytes respectively for nested calls.

### ABI

- Role: L0.
- Symbol: `libp2p_quic_emit`, local to its object.
- Convention: the core ABI in section 6 of ARCHITECTURE.md. Arguments enter in x0–x2, rdi/rsi/rdx or a0–a2. Status returns in x0, rax or a0 on ARM64, x86-64 or RISC-V respectively.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/quic-emit.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.QuicEmit.ARM64.equal`](../../lean/Proofs/QuicEmitARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QuicEmitARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QuicEmit.X86_64.equal`](../../lean/Proofs/QuicEmitX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QuicEmitX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.QuicEmit.RISCV64.equal`](../../lean/Proofs/QuicEmitRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/QuicEmitRISCV64Equal.lean) | Linux |

## Function `libp2p_quic_gather`

Writes the asm-quic events of every QUIC connection.

### Signature

```
libp2p_quic_gather() -> full
```

### Function does

- New dial: DIAL with the connection handle as tag, the UDP socket ID, the address and the peer ID the dial expects.
- Close asked for: CLOSE of the asm-quic handle.
- Open connection: `libp2p_quic_emit` for each stream; frees each dead stream.
- Gives 1 when the event list ran out of room, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 288 bytes on x86-64 (return address included), 288 bytes on ARM64, 304 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_quic_gather`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V). It returns 1 or 0, not a status.

## Function `libp2p_quic_pump`

Runs asm-quic for one step.

### Signature

```
libp2p_quic_pump()
```

### Function does

- Each round: `libp2p_quic_actions`, then `libp2p_quic_gather`.
- Then `quic_step` with the asm-quic tick of the step, the event list and the scratch of `quic_step` in the libp2p scratch, when the list holds events or the asm-quic deadline is due. Then drops the events it accepted.
- At most 16 rounds.
- Stops when the action room runs out, or when nothing is left to do or due.
- Wakeup: now while events or actions wait; else the asm-quic deadline, rounded up to a ms.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_quic_pump`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).

## Type `DatagramEvent`

The shell received a UDP datagram.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `socket` | u64 | The UDP socket ID that `libp2p_shell_bind` gave |
| 24 | `addr` | [`Address`](node.md#type-address) | The sender |
| 56 | `count` | u64 | Bytes of the datagram, 0 to `LIBP2P_DATAGRAM_MAX` |
| 64 | `bytes` | `count` bytes | The datagram |

### Rules

- Kind `LIBP2P_EVENT_DATAGRAM`, size from `LIBP2P_EV_DG_DATA` + `count` rounded up to 8, at most `LIBP2P_EV_DG_DATA` + `LIBP2P_DATAGRAM_MAX`.
- Needs QUIC on in the config.
- A step takes it only while the event list for asm-quic has room for it; else it stays for a later step.

## Type `SendDatagramAction`

The shell sends a UDP datagram.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `socket` | u64 | The UDP socket ID |
| 24 | `addr` | [`Address`](node.md#type-address) | The receiver |
| 56 | `count` | u64 | Bytes of the datagram |
| 64 | `bytes` | `count` bytes | The datagram |

### Rules

- Kind `LIBP2P_ACTION_SEND_DATAGRAM`.
- The shell sends it with `sendto`, or drops it when the OS does not take it: QUIC sends again what is lost.

## Test vectors

- The [STREAM_ACKED suite](https://github.com/bitminetech/asm-libp2p/blob/82a5b70be37beba95f859d452c63b37fa37c1bc1/tests/runner/q-acked.c) exercises the direct and dispatch entries. The 18 cases cover misses, live records, stale handles, underflow and unsigned boundaries. Expected counter values follow the saturating subtraction in the function requirements. The [reference suite](https://github.com/bitminetech/asm-libp2p/blob/82a5b70be37beba95f859d452c63b37fa37c1bc1/verification/q-acked/ReferenceVectors.lean) checks the same inputs and offsets in Lean.

- Runner scenarios ([tests/runner/](../../tests/runner/)): quic, quic_streams, quic_loss, quic_dial_fails, quic_gossip and quic_mixed carry datagrams between nodes in memory.
- Shell loop test ([tests/shell/](../../tests/shell/)): round 3 runs two nodes over 127.0.0.1 UDP.
- transport-interop of libp2p/test-plans over quic-v1 ([tests/interop/](../../tests/interop/)): 12 implementations, both directions.
- The live mainnet test ([tests/mainnet/](../../tests/mainnet/)) dials consensus clients over QUIC.

## Results

<!-- CI generates the tick table for each function here. -->

### `libp2p_quic_config`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_peer_id_proto`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_qroom`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_qevent`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_qclose`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_qreset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_qev_drop`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_datagram`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_qconn_of`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_qconn_bind`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_qstream_of`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_qstream_bind`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_qreason`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_quic_need`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_quic_actions`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_quic_action`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_q_send`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_q_connected`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_q_dial_failed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_q_closed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_q_opened`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_q_data`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_q_fin`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_q_reset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_q_acked`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_quic_emit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_quic_gather`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_quic_pump`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |
