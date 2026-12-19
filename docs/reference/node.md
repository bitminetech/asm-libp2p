# Node

The node: config, state, step, events.

## Contents

### Functions

- [`libp2p_state_size`](#function-libp2p_state_size): gives the bytes of the state for a config.
- [`libp2p_init`](#function-libp2p_init): builds the state of a node.
- [`libp2p_step`](#function-libp2p_step): handles events and gives actions.
- [`libp2p_layout`](#function-libp2p_layout): checks a config and lays out the state.
- [`libp2p_check_event`](#function-libp2p_check_event): checks one event before any is handled.
- [`libp2p_check_addr`](#function-libp2p_check_addr): checks an address.
- [`libp2p_event_room`](#function-libp2p_event_room): gives the action room an event may need.
- [`libp2p_event`](#function-libp2p_event): hands one event to the function of its kind.
- [`libp2p_free_kept`](#function-libp2p_free_kept): frees the RPC blocks of the last PARTIAL actions.
- [`libp2p_timers`](#function-libp2p_timers): runs the deadlines of a step.
- [`libp2p_copy`](#function-libp2p_copy): copies bytes.
- [`libp2p_zero`](#function-libp2p_zero): writes zero bytes.
- [`libp2p_equal`](#function-libp2p_equal): compares bytes.
- [`libp2p_compare`](#function-libp2p_compare): compares two byte strings.
- [`libp2p_hash`](#function-libp2p_hash): hashes bytes for the hash tables.
- [`libp2p_heap_alloc`](#function-libp2p_heap_alloc): takes a heap block.
- [`libp2p_heap_free`](#function-libp2p_heap_free): gives a heap block back.
- [`libp2p_random`](#function-libp2p_random): draws random bytes.
- [`libp2p_random_below`](#function-libp2p_random_below): draws a random number below a bound.
- [`libp2p_reseed`](#function-libp2p_reseed): mixes entropy into the DRBG.
- [`libp2p_action`](#function-libp2p_action): starts an action.
- [`libp2p_room`](#function-libp2p_room): gives the action room left.
- [`libp2p_action_shrink`](#function-libp2p_action_shrink): shortens the last action.
- [`libp2p_wake_at`](#function-libp2p_wake_at): asks for a wakeup.
- [`libp2p_slot`](#function-libp2p_slot): finds the slot of a handle.
- [`libp2p_conn`](#function-libp2p_conn): finds a connection by handle.
- [`libp2p_stream`](#function-libp2p_stream): finds a stream by handle.
- [`libp2p_peer`](#function-libp2p_peer): finds a connected peer by handle.
- [`libp2p_handle`](#function-libp2p_handle): gives the handle of a slot.
- [`libp2p_alloc_slot`](#function-libp2p_alloc_slot): takes a free slot.

### Types

- [`Config`](#type-config): the input of `libp2p_init`.
- [`ProtocolEntry`](#type-protocolentry): a protocol ID.
- [`Tick`](#type-tick): the time and entropy of a step.
- [`StepResult`](#type-stepresult): the output of `libp2p_step`.
- [`ByteList`](#type-bytelist): a list of bytes with its buffer size.
- [`Address`](#type-address): an IP address and TCP or UDP port.
- [`Handle`](#type-handle): a reference to a connection, stream, peer or message.
- [`Event`](#type-event): the header of every event.
- [`Action`](#type-action): the header of every action.
- [`WakeupAction`](#type-wakeupaction): when the next step is due.
- [`State`](#type-state): the state of a node.
- [`Scratch`](#type-scratch): the work area of a step.
- [`HeapBlock`](#type-heapblock): a block of the state heap.

### Constants

- `LIBP2P_SCRATCH_SIZE`: the scratch `libp2p_step` needs.
- `LIBP2P_ACTIONS_MIN`: the action room `libp2p_step` needs after the 24-byte header.
- `LIBP2P_STATE_VERSION`: the version `libp2p_init` writes.

## Spec

- Document: [p2p-interface.md](https://github.com/ethereum/consensus-specs/blob/313cbfe561517a81eb11607fea7c6985e562eaa9/specs/phase0/p2p-interface.md), consensus-specs at commit 313cbfe; and [connections/README.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/connections/README.md), libp2p/specs at commit c750236.
- Section: the network of an Ethereum consensus client: TCP with Noise and mplex or yamux, QUIC v1 through asm-quic ([quic.md](quic.md)), gossipsub v1.1, v1.2 and v1.3 with the Partial Messages extension. ARCHITECTURE.md section 6 gives the event and action model.

## Integration

| Item | Value |
|---|---|
| Startup | `libp2p_shell_clock` gives the time and entropy for `libp2p_init`; `libp2p_shell_init` builds the shell context; `libp2p_shell_listen` opens listening sockets; `libp2p_shell_bind` opens UDP sockets for QUIC |
| Link | `libasm-libp2p.a`, with the asm-crypto objects (sha256, hmac, chacha20, aes, x25519, p256, secp256k1, sha512, ed25519) and the asm-quic `quic.o` that `platform/<OS>/build.sh` makes |
| Event loop | The application owns it: it calls `libp2p_step` with a fresh tick and the events since the last step, and passes the events it did not accept again |
| Actions | After a step returns 0, `libp2p_shell_perform` does its shell actions and adds their results to the events; the application handles the other actions |
| Wakeup | The application waits with `libp2p_shell_wait` until the WAKEUP time or socket activity |
| Buffers | Scratch of `LIBP2P_SCRATCH_SIZE` bytes; action room of `LIBP2P_ACTIONS_MIN` bytes after the 24-byte header |
| Message IDs | The application computes them as the consensus specs define, after MESSAGE, and judges each new message with VALIDATION |
| Request/response | The application runs it on OPEN_STREAM, STREAM_WRITE, STREAM_CLOSE and the STREAM actions |
| QUIC | The config sets `quic` on, with `LIBP2P_QUIC_ACCEPT` to take connections that peers dial to a bound socket; DIAL names `LIBP2P_QUIC` and a socket ID of `libp2p_shell_bind`; the application builds and reads `/ip4/.../udp/.../quic-v1` multiaddrs |
| Partial messages | The application encodes groups, parts metadata and partial messages: it joins with PARTIAL_SUBSCRIBE, gets PARTIAL, PARTIAL_PEERS and PARTIAL_GOSSIP, and sends with PARTIAL_SEND |
| Shutdown | `libp2p_shell_close` |
| Concurrency | One thread at a time for a state and its shell context |

## Function `libp2p_state_size`

Gives the bytes of the state that `libp2p_init` builds for a config.

### Signature

```
libp2p_state_size(config, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | [`Config`](#type-config) |
| `size` | output | u64 |

### Returns

- `LIBP2P_OK`: `size` holds the state bytes.
- `LIBP2P_INVALID_CONFIG`: The config breaks a rule of [`Config`](#type-config). `size` is unchanged.

### Caller must

- Set the `size` field of `config` to its bytes, the protocol part included.
- Pass buffers that start at a multiple of 8.

### Function does

- Checks the config as `libp2p_init` does.
- Adds the fixed fields and each table of the config: connections, streams, peers, topics, peer x topic entries, the seen cache and its index, the message cache and its index, pending messages, promises, protocols, then the heap at a multiple of 64.
- With QUIC on: then the asm-quic stream map and connection map (a u32 for each slot), the event list for asm-quic, the action list of asm-quic, and the asm-quic state at a multiple of 64, which `quic_state_size` sizes.

### Function never

- Writes more than `size` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 904 bytes on x86-64 (return address included), 896 bytes on ARM64, 944 bytes on RISC-V, callees included, the most the test runner measured.

### ABI

- Role: L2.
- Symbol: `libp2p_state_size` (`_libp2p_state_size` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `config`, `size`.

## Function `libp2p_init`

Builds the state of a node from a config.

### Signature

```
libp2p_init(config, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | [`Config`](#type-config) |
| `state` | output | [`State`](#type-state) |

### Returns

- `LIBP2P_OK`: `state` holds a node with no connections.
- `LIBP2P_BUFFER_TOO_SMALL`: The `size` field of `state` is below what `libp2p_state_size` gives. Nothing is written.
- `LIBP2P_INVALID_CONFIG`: The config breaks a rule of [`Config`](#type-config). Nothing is written.
- `LIBP2P_INVALID_KEY`: A secp256k1 private key is 0 or at least the group order. Nothing is written.

### Caller must

- Set the `size` field of `config` to its bytes, and the `size` field of `state` to its bytes.
- Pass 32 fresh random bytes in `entropy` of the config.
- Keep `state` apart from `config`.
- Pass buffers that start at a multiple of 8.

### Function does

- Checks the config and the state size before it writes anything.
- Writes the public key: compressed secp256k1 (33 bytes) or Ed25519 (32 bytes), and the peer ID: the identity multihash of the PublicKey protobuf.
- Keys the DRBG with SHA-256 of the entropy, and draws the static X25519 key of Noise from it.
- Signs "noise-libp2p-static-key:" and the static public key with the identity key, and keeps the NoiseHandshakePayload.
- Copies the fixed config fields and the protocol list into the state.
- Makes every table empty and the heap one free block.
- Sets the first heartbeat at `now` + `heartbeat_ms`, and the first score decay at `now` + `decay_interval_ms`.
- With QUIC on: marks every entry of the asm-quic maps unused, makes the event and action lists of asm-quic empty, and builds the asm-quic state with `quic_init`: the config of `libp2p_quic_config`, with a seed of 32 bytes drawn from the DRBG.

### Function never

- Writes more than `state` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 4280 bytes on x86-64 (return address included), 4320 bytes on ARM64, 4448 bytes on RISC-V, callees included, the most the test runner measured.

### ABI

- Role: L2.
- Symbol: `libp2p_init` (`_libp2p_init` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `config`, `state`.

## Function `libp2p_step`

Handles the events since the last step, runs the timers, and gives the actions of the node.

### Signature

```
libp2p_step(state, tick, events, scratch, actions, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | [`State`](#type-state) |
| `tick` | input | [`Tick`](#type-tick) |
| `events` | input | [`ByteList`](#type-bytelist) of [`Event`](#type-event) values |
| `scratch` | scratch | [`Scratch`](#type-scratch) |
| `actions` | output | [`ByteList`](#type-bytelist) of [`Action`](#type-action) values |
| `result` | output | [`StepResult`](#type-stepresult) |

### Returns

- `LIBP2P_OK`: The events in `result` are handled and `actions` holds the actions.
- `LIBP2P_BUFFER_TOO_SMALL`: The `size` of `scratch` is below `LIBP2P_SCRATCH_SIZE`, or the `size` of `actions` is below `LIBP2P_ACTIONS_MIN` + 24. Nothing changes.
- `LIBP2P_INVALID_EVENT`: An event breaks a rule of its kind. Nothing changes.

### Caller must

- Pass a state that `libp2p_init` built, and no other step on it at the same time.
- Pass a fresh tick: the monotonic time in ms and in microseconds from one clock, the Unix time in seconds, and 32 fresh random bytes.
- Set the `size` fields of `scratch` and `actions`.
- Keep every buffer apart from the others.
- Pass buffers that start at a multiple of 8.
- Perform the shell actions (DIAL, ADOPT, REFUSE, SEND, CLOSE, SEND_DATAGRAM) in order, and pass their results as events of a later step.

### Function does

- Checks the scratch size, the action room and every event first.
- Takes the time of the tick, or the time of the last step when the tick is earlier.
- Mixes the entropy of the tick into the DRBG: the key becomes SHA-256 of the key and the 32 bytes.
- Frees the RPC blocks that the PARTIAL actions of the last step referred to (`libp2p_free_kept`).
- With QUIC on: writes the asm-quic tick (the microseconds and Unix time of the tick, 32 bytes from the DRBG), then hands on the actions the last `quic_step` left (`libp2p_quic_actions`).
- Handles the events in order while the action room left covers what the next event may need (`libp2p_event_room`), and writes the count handled to `result`.
- Runs the timers: upgrade deadlines, validation deadlines, retained scores, the gossipsub heartbeat and score decay.
- With QUIC on: runs asm-quic (`libp2p_quic_pump`). Its actions become SEND_DATAGRAM actions and changes of connections and streams; the queued bytes of QUIC streams become asm-quic events.
- Turns queued bytes into SEND actions while each TCP connection has send window.
- Ends the actions with one WAKEUP: the time of the next deadline (the asm-quic deadline rounded up to a ms included), at most 60 s ahead, or now when events are left.
- Holds the state in x27, r15 or s9 and the scratch in x28, r14 or s10 while it runs; no function it calls changes them.

### Function never

- Writes more than `state`, `scratch`, `actions`, `result` and its own stack.
- Keeps a pointer after it returns.
- Reads an event past the count it handled.
- Makes an OS call.

### Effects

- Events past the count in `result` are not accepted; the caller passes them again in the next step.
- The state owns every connection, stream and message; the caller refers to them by handle.

### Limits

- Stack: 3416 bytes on x86-64 (return address included), 3536 bytes on ARM64, 3808 bytes on RISC-V, callees included, the most the test runner measured.

### ABI

- Role: L2.
- Symbol: `libp2p_step` (`_libp2p_step` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `tick`, `events`, `scratch`, `actions`, `result`.

## Function `libp2p_layout`

Checks a config and writes the offsets and counts of the state tables.

### Signature

```
libp2p_layout(config, tables) -> status, size
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | [`Config`](#type-config) |
| `tables` | output | the table fields of a [`State`](#type-state), from `ST_TABLES` |

### Returns

- `LIBP2P_OK`: `tables` holds the offsets and counts; the second value is the state size.
- `LIBP2P_INVALID_CONFIG`: The config breaks a rule of [`Config`](#type-config); the size is 0.

### Function does

- Applies every rule of [`Config`](#type-config). With QUIC on, `quic_state_size` also checks the asm-quic config of `libp2p_quic_config`.
- Lays out the tables in this order: connections, streams, peers, topics, peer x topic, seen, seen index, message cache, its index, pending, promises, protocols, IDONTWANT rings, heap; with QUIC on, then the asm-quic stream map, connection map, event list, action list and state.

### Function never

- Writes more than `tables` and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 304 bytes on x86-64 (return address included), 304 bytes on ARM64, 320 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_layout`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the status in x0, rax or a0 and the size in x1, rdx or a1.
- Argument order: `config`, `tables`.

## Function `libp2p_check_event`

Checks one unvalidated event before the dispatcher handles any event in the list.

### Signature

```
libp2p_check_event(event, extent, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | Unvalidated bytes of one [event](#type-event) and any remaining events |
| `extent` | input | One little-endian u64 containing the independently established number of accessible bytes starting at `event` |
| `state` | input | Read-only node state with its initialized 2,048-byte configuration prefix |

### Returns

- Returns `0` for a valid event and `2` for an invalid or truncated event. The enclosing step translates failure to `LIBP2P_INVALID_EVENT` before committing any changes.

### Caller must

- Supply eight-byte-aligned input buffers of the declared extents without address wraparound. Keep the bytes stable and the private stack separate. The event extent may be zero.
- Treat validation fields, feature switches and configured limits as public under the [model assumptions](../models/check-event.md).

### Function does

- Checks the available extent before reading the event header. Requires an eight-byte multiple of at least 24 bytes within the extent, a known kind and its complete fixed fields.
- Checks kind-specific lengths, counts, proposal names, feature flags and variable parts. For events with addresses, checks family and port through [address validation](#function-libp2p_check_addr).

### Function never

- Changes the event, extent or node, retains a pointer, queues an action or makes an OS call.

### Limits

- Uses at most 16 private stack bytes, including any nested return address. Allow eight additional bytes on x86-64 for the incoming return address.
- Retires at most 9,049 modeled instructions including address validation.

### ABI

- Role: L0.
- Symbol: `libp2p_check_event`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `event`, `extent`, `state`.

### Reference

- The [Lean reference](../../lean/Reference/CheckEventValidation.lean) defines acceptance and the two possible statuses for all 24 event kinds.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/check-event.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.CheckEvent.ARM64.equal`](../../lean/Proofs/CheckEventARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/CheckEventARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.CheckEvent.X86_64.equal`](../../lean/Proofs/CheckEventX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/CheckEventX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.CheckEvent.RISCV64.equal`](../../lean/Proofs/CheckEventRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/CheckEventRISCV64Equal.lean) | Linux |

## Function `libp2p_check_addr`

Checks the family and port of an address.

### Signature

```
libp2p_check_addr(addr) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `addr` | Input | [`Address`](#type-address) |

### Returns

- `0` when the family is 4 or 6 and the port is at most 65535.
- `2` when either field is invalid.

### Caller must

- Supply a readable 32-byte Address at an 8-byte-aligned address.
- Exclude concurrent writes to the Address for the duration of the call.

### Function does

- Reads the little-endian u64 family and port at byte offsets 0 and 8.
- Leaves the Address unchanged.
- Uses the same instruction and address trace for either status at fixed argument addresses.

### Function never

- Makes an OS call.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return address and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_check_addr`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `addr`.

### Reference

- [Address validation reference](../../lean/Reference/CheckAddr.lean).
- [Pinned Address and event layout](https://github.com/bitminetech/asm-libp2p/blob/30947ae28fc5710c62c13d8c339f1289f0301232/include/libp2p.inc).

### Proofs

- [ARM64](../../lean/Requirements/CheckAddrARM64Equal.lean).
- [x86-64](../../lean/Requirements/CheckAddrX86_64Equal.lean).
- [RISC-V](../../lean/Requirements/CheckAddrRISCV64Equal.lean).

## Function `libp2p_event_room`

Gives the action bytes that handling one event may need.

### Signature

```
libp2p_event_room(state, event, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Aligned [`State`](#type-state) with the peer table and QUIC event list |
| `event` | input | Aligned [`Event`](#type-event) in its independently bounded input list |
| `result` | output | Aligned eight-byte unsigned action-room requirement |

The result word is disjoint from the input buffers. The step validates each
event against the used prefix of its input list before calling this helper.
For DATAGRAM, the initialized QUIC list has a 24-byte header followed by the
used prefix and its available room. The sentinel defers the event under a
successful sizing call.

### Function does

- Gives 64 + 16 for each byte of a RECEIVED event.
- Gives 16384 for CLOSED, DIAL_FAILED and DISCONNECT, which can end a connection and its streams.
- Gives `LIBP2P_ACT_PL_TOPIC` + `LIBP2P_MAX_TOPIC` + 16 for each peer slot for PARTIAL_PEERS.
- Gives 0 for DATAGRAM, which makes no action; all ones when the event list for asm-quic has no room for it, so it waits for a later step.
- Gives 1024 for any other kind.

### Function never

- Changes the State or event buffer, or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_event_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), returning status 0 after writing the result word.
- Argument order: `state`, `event`, `result`.

## Function `libp2p_event`

Handles one checked event by calling the function of its kind.

### Signature

```
libp2p_event(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`Event`](#type-event) |

### Function does

- Calls the `libp2p_on_<kind>` function of the event kind, with a direct call.
- For DIAL_FAILED and CLOSED, passes the state, a pointer to the connection handle at event offset 16, the action list and a pointer to the current time.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_event`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `event`.

## Function `libp2p_free_kept`

Frees the RPC blocks that the PARTIAL actions of the last step referred to.

### Signature

```
libp2p_free_kept(state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | [State](#type-state) including the allocator and retained RPC list |

### Returns

- Returns zero when the retained list is empty.

### Caller must

- Pass the exclusively owned, eight-byte-aligned state with a valid heap and independent accessible extent. Keep it apart from code and stack. Finish all uses of the previous step's PARTIAL buffers before this call.
- Supply a finite list of distinct live allocations. The u64 at byte 1984 holds the first state-relative payload offset. Each header's `HB_NEXT` word eight bytes before the payload holds the next offset. Zero ends the list.
- Maintain the [heap release](#function-libp2p_heap_free) invariants at each position of this list in release order. The heap begins at or after byte 1992. Each retained block occupies at least 64 bytes.

### Function does

- Reads the next link and installs it as the head before returning that allocation to the heap. Repeats until the head is zero. An empty list leaves state unchanged.

### Function never

- Releases the same allocation twice, reads a link after releasing its block, accesses an RPC payload as message data, calls the OS or retains a pointer into the caller's stack.

### Effects

- Ends ownership of the retained blocks. The allocator can reuse their storage. Stale payload bytes can remain in private state.

### Limits

- For N retained blocks, the instruction bound including all allocator calls is 8 + 940N on x86-64 and ARM64 and 9 + 940N on RISC-V. At most 2^34 blocks fit. Stack use is at most 40 bytes on x86-64 including both return addresses and 32 bytes on ARM64 and RISC-V.
- Buffer and stack addresses, links and allocator metadata are public. The [model](../models/free-kept.md) records the timing and memory assumptions.

### ABI

- Role: L0.
- Symbol: `libp2p_free_kept`, local to its object.
- Pass the state pointer as the sole argument and return a u64 status under the section 6 core ABI.

### Reference

- The [list release reference](../../lean/Reference/FreeKept.lean) implements the [pinned requirement](https://github.com/bitminetech/asm-libp2p/blob/854d4d2e4e821db52e7841940aaa0965dd4ecbb4/docs/reference/node.md#function-libp2p_free_kept) using the [heap allocator reference](../../lean/Reference/HeapFree.lean).

### Proofs

- [Libp2p.FreeKept.X86_64.equal](../../lean/Requirements/FreeKeptX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.FreeKept.ARM64.equal](../../lean/Requirements/FreeKeptARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.FreeKept.RISCV64.equal](../../lean/Requirements/FreeKeptRISCV64Equal.lean) covers Linux.
- The [linked checker](../../verification/free-kept/check-linked.py) checks the call from step and the complete list release and heap release images.

## Function `libp2p_timers`

Runs the upgrade deadlines and the gossipsub timers, and asks for a wakeup at the next deadline.

### Signature

```
libp2p_timers()
```

### Function does

- Closes a TCP connection whose upgrade passed its deadline: CONNECT before the TCP connection opened, else HANDSHAKE.
- Asks for a wakeup at the deadline of each TCP connection still in its upgrade.
- Skips QUIC connections: asm-quic times their handshakes with `handshake_ms`.
- Runs `libp2p_gossip_timers`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_timers`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).

## Function `libp2p_copy`

Copies bytes forward between bounded buffers.

### Signature

```
libp2p_copy(job, source, state) -> status
```

| Name | Role | Type |
|---|---|---|
| `job` | input | 48 bytes, six little-endian u64 words |
| `source` | input | `source_extent` readable bytes |
| `state` | state | `state_extent` readable and writable bytes |

The job words are mode, source extent, state extent, source offset, destination
offset, and count, in that order.

### Caller must

- Supply separate 8-byte-aligned buffers and establish the declared extents independently.
- Use mode 0 to copy from source to state.
- Use mode 1 to copy within state. Supply a separate valid empty source and set source extent to zero.

### Function does

- Check both ranges before accessing payload bytes. In mode 1, permit identical
  offsets, a destination below the source, or disjoint ranges.
- Copy count bytes and return `LIBP2P_OK`. A zero count accesses no payload bytes.
- Return `LIBP2P_BUFFER_TOO_SMALL` for an out-of-bounds range and
  `LIBP2P_INVALID_CONFIG` for an invalid mode, nonzero source extent in
  mode 1, or unsupported overlap. On rejection it leaves all buffers intact.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_copy`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `job`, `source`, `state`.

## Function `libp2p_zero`

Clears one byte subrange of a writable buffer.

### Signature

```
libp2p_zero(job, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `job` | Input | Zero job buffer |
| `state` | State | Writable buffer with an independently accessible extent |

### Inputs

The zero job has three little-endian unsigned 64-bit fields.

| Offset | Field |
|---:|---|
| 0 | Accessible state extent in bytes |
| 8 | Start offset within state |
| 16 | Number of bytes to clear |

### Outputs

There are no separate output buffers.

### Requirements

The job and state bases are 8-byte aligned. The job contains 24 readable
bytes. The state extent is independently established and its range fits the
address space. The complete writable range is disjoint from the job, code,
constants and the callee stack. The selected offset may be unaligned.

### Function does

- Returns status 1 with state unchanged if the offset exceeds the extent or
  the count exceeds the extent minus the offset.
- Otherwise writes zero to the selected bytes and returns status 0. A
  zero count leaves state unchanged, including at the end of the extent.
- Leaves the other bytes of state unchanged.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return address, and
  0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol `libp2p_zero`, local to its object.
- Uses the core ABI in ARCHITECTURE.md Section 6.
- Argument order is `job`, `state`.

## Function `libp2p_equal`

Compares the selected subranges of two independently accessible byte buffers.

### Signature

```
libp2p_equal(job, left, right, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `job` | input | Five little-endian u64 words in 40 bytes, aligned to 8 bytes |
| `left` | input | Byte buffer of the independently established left extent, aligned to 8 bytes |
| `right` | input | Byte buffer of the independently established right extent, aligned to 8 bytes |

The job fields in order are left extent, left offset, right extent, right
offset, and count. The caller establishes the extents and may pass
overlapping read-only buffers. Their complete ranges fit in the address
space.

### Outputs

| Name | Role | Type |
|---|---|---|
| `result` | output | Little-endian u64 aligned to 8 bytes, disjoint from inputs, code and the callee stack |

### Function does

- Returns status 0 and writes 1 for equal subranges and 0 for unequal subranges. Two empty subranges are equal.
- Returns status 1 for an offset or count outside either accessible extent, leaving the result unchanged.
- Reads both selected subranges in full on success. Job fields, buffer addresses and access permissions are public. The compared bytes are secret and only the equality result is disclosed.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_equal`, local to its object.
- Convention: the core buffer and status ABI for each ISA in ARCHITECTURE.md section 6.
- Argument order: `job`, `left`, `right`, `result`.

## Function `libp2p_compare`

Compares two byte strings of their own lengths.

### Signature

```
libp2p_compare(a, alen, b, blen) -> 1 or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | `alen` bytes |
| `alen` | input | u64 |
| `b` | input | `blen` bytes |
| `blen` | input | u64 |

### Function does

- Gives 1 when the lengths and the bytes are equal, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_compare`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 1 or 0, not a status.
- Argument order: `a`, `alen`, `b`, `blen`.

## Function `libp2p_hash`

Hashes the exact input bytes with FNV-1a 64 for the internal cache and hash tables.

### Signature

```
libp2p_hash(bytes, count, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | Raw byte buffer. The caller establishes an accessible extent of at least `count` bytes. |
| `count` | input | Fixed 8-byte little-endian u64 buffer holding the byte count, including zero. |
| `result` | output | Fixed 8-byte little-endian u64 buffer. |

Each buffer starts at an address divisible by eight. The result's accessible extent is disjoint from the inputs, the code, and the callee stack.

### Function does

- Starts at the offset basis `0xcbf29ce484222325`. In byte order, XORs each zero-extended byte into the accumulator and multiplies by `0x100000001b3` modulo 2⁶⁴.
- Writes the accumulator to `result` and returns status zero. An empty input yields the offset basis without reading payload bytes.

### Function never

- Reads padding, room beyond the input count, or the previous result.
- Changes the input or makes an OS call.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return address, and 0 bytes on ARM64 and RISC-V.
- Instruction count grows linearly with the public byte count. The addresses and branches of the hash depend on the public buffer addresses and count, independently of the input byte values.

### ABI

- Role: L0.
- Symbol: `libp2p_hash`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `bytes`, `count`, `result`. Return register holds status.

## Function `libp2p_heap_alloc`

Reserves a block of the state heap and reports its payload offset.

### Signature

```
libp2p_heap_alloc(state, size, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Exclusive node state through the end of the live heap |
| `size` | input | Separate aligned u64 buffer containing the requested payload size in bytes |
| `offset` | output | Separate aligned u64 buffer for the state-relative payload offset or zero |

### Returns

- Returns status 0 on every valid call. A zero output means allocation failed.

### Caller must

- Supply aligned readable and writable state and independent size and output buffers. Separate writable storage from the code, return address and return slot. Hold exclusive ownership of the allocator and output until return.
- Supply a consistent [heap](../../include/state.inc) beginning at an eight-byte boundary at or after byte 1992. The heap has power-of-two capacity from 64 KiB to 1 TiB. The usage count includes allocated headers. Free blocks of order k occupy 2^k bytes and align to that size relative to the heap. Each order list uses reciprocal links with the all-ones sentinel. The low 32 tag bits contain the order and the high 32 bits contain 1 for free blocks or 0 for allocated blocks.
- Meet the [bounds on every candidate and successor](../../lean/Requirements/HeapAlloc.lean). Treat the request, allocator metadata and addresses as public. Initialize newly acquired storage before exposing its contents.

### Function does

- Selects the least order of at least 6 with space for the requested payload and its 16-byte header. The comparison works for every u64 request, including sizes whose sum with 16 exceeds a word.
- Removes the head of the first available list at that order or higher and clears the successor's backward link if present. Splits larger blocks in half and puts each upper half on the corresponding empty list.
- Marks the lower block allocated, adds its full size to usage and writes the offset just beyond its header. If no block qualifies, writes zero and leaves state unchanged.

### Function never

- Accesses an existing live payload, modifies the size buffer or writes outside the specified metadata edits and the separate offset word.
- Calls a routine, invokes a callback or makes an OS call.

### Effects

- A nonzero result transfers a block to the caller. The payload may contain stale data. Release it with [heap free](#function-libp2p_heap_free) after its last use.

### Limits

- At most 34 splits and 2600 modeled instructions.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_heap_alloc`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `size`, `offset`.

### Reference

- [Allocator reference](../../lean/Reference/HeapAlloc.lean) and [model assumptions](../models/heap-alloc.md).

### Proofs

- `equal` for [x86-64](../../lean/Proofs/HeapAllocX86_64Equal.lean), [ARM64](../../lean/Proofs/HeapAllocARM64Equal.lean) and [RISC-V](../../lean/Proofs/HeapAllocRISCV64Equal.lean).

## Function `libp2p_heap_free`

Returns one allocation to the state heap and coalesces free buddies.

### Signature

```
libp2p_heap_free(state, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Exclusive node state with a live heap |
| `offset` | input | Separate aligned u64 buffer containing zero or the state-relative payload offset returned by `libp2p_heap_alloc` |

### Returns

- Returns 0 on every valid call.

### Caller must

- Supply aligned, independently sized storage through the end of the heap and a readable offset word. Keep writable state separate from the offset buffer, code, return address and return slot.
- Supply a consistent allocator. The heap starts at an eight-byte boundary after the fixed state fields. Its size is a power of two from 64 KiB to 1 TiB. Each block is aligned relative to the heap at its own order, at least 6. The low 32 bits of its tag contain the order. The high 32 bits are 1 for a free block and 0 for an allocated block.
- For a nonzero offset, transfer a live allocation with a 16-byte header and sufficient accounted usage. End outstanding accesses before release. Supply valid reciprocal free-list links with the all-ones sentinel and disjoint metadata for later orders as specified by [the layout requirements](../../lean/Requirements/HeapFree.lean).
- Keep the heap exclusive throughout. Treat the offset, usage and allocator metadata as public. Protect payloads and any residual bytes in unused space. Use only public information to choose when to call.

### Function does

- Leaves memory unchanged for zero. Otherwise subtracts the original block size once.
- Unlinks each consecutive equal-order free buddy, repairs its neighbors or list head, clears its free flag and selects the lower address for the parent.
- Inserts the maximal coalesced block at the front of its order list. Updates the former head's back link when present.

### Function never

- Reads the private contents of an allocated payload or changes bytes outside the reference edits.
- Allocates memory, calls another routine or invokes a callback.

### Effects

- Releases ownership of the allocation and updates heap metadata. No OS effects. Released storage may retain old bytes.

### Limits

- At most 34 merges and 108 word stores. At most 922 modeled instructions on ARM64 and 930 on x86-64 or RISC-V.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_heap_free`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `offset`.

### Reference

- [Allocator reference](../../lean/Reference/HeapFree.lean) and [model assumptions](../models/heap-free.md).

### Proofs

- `equal` for [x86-64](../../lean/Proofs/HeapFreeX86_64Equal.lean), [ARM64](../../lean/Proofs/HeapFreeARM64Equal.lean) and [RISC-V](../../lean/Proofs/HeapFreeRISCV64Equal.lean).

## Function `libp2p_random`

Draws one 32-byte block from the node DRBG.

### Signature

```
libp2p_random(drbg, block) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `drbg` | state | 32 key bytes and a little-endian u64 counter |
| `block` | output | 32 bytes |

### Returns

- Returns status 0 for every admitted pair of buffers.

### Caller must

- Supply separate 8-byte-aligned buffers and a private stack, all disjoint from code and constants.
- Give the function exclusive read and write access to the DRBG and exclusive write access to the output. Protect the contents of both buffers and the stack.
- Initialize the generator and reseed before reusing any key and counter pair.

### Function does

- Writes SHA-256 of the entry key followed by the eight entry counter bytes. Advances the counter once modulo 2⁶⁴.

### Function never

- Changes the key, retains pointers, queues actions or makes an OS call.

### Effects

- Overwrites the block and updates the counter. No work remains pending at return.

### Limits

- The whole call needs at most 592 stack bytes on x86-64 including the caller return address, 496 on ARM64 and 560 on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_random`, local to its object.
- Convention: the core ABI for each ISA in ARCHITECTURE.md section 6.
- Argument order: `drbg`, `block`. Callers pass the address of the key at state offset 24.

### Reference

- [RandomBlock](../../lean/Reference/RandomBlock.lean) applies EthLib SHA-256 to the 40-byte entry state.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/random.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.RandomBlock.ARM64.equal`](../../lean/Proofs/RandomBlockARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RandomBlockARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.RandomBlock.X86_64.equal`](../../lean/Proofs/RandomBlockX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RandomBlockX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.RandomBlock.RISCV64.equal`](../../lean/Proofs/RandomBlockRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RandomBlockRISCV64Equal.lean) | Linux |

## Function `libp2p_random_below`

Draws one number below a positive bound.

### Signature

```
libp2p_random_below(drbg, selection) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `drbg` | state | 32 key bytes and a little-endian u64 counter |
| `selection` | state | little-endian u64 holding the bound on entry and the selected index on return |

### Returns

- Returns status 0 for every admitted call.

### Caller must

- Supply an initialized generator and a bound from 1 through 2⁶⁴ − 1.
- Provide exclusive read and write access to both 8-byte-aligned state buffers and a private stack. Keep them disjoint from each other and from code and constants.
- Protect the key, counter, index and stack contents. Reseed before any key and counter pair repeats.

### Function does

- Calls [`libp2p_random`](#function-libp2p_random) once. Replaces the bound with the little-endian value of the first eight bytes of the returned block modulo that bound.
- Advances the counter exactly once modulo 2⁶⁴. The modulo operation retains the existing sampling bias for bounds that do not divide 2⁶⁴.

### Function never

- Changes the key, retains pointers, queues actions or makes an OS call.

### Effects

- Updates only the counter and selection outside the private stack. Leaves no pending work.

### Limits

- The whole call needs 640 stack bytes on x86-64 including the caller return address, 560 on ARM64 and 608 on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_random_below`, local to its object.
- Convention: the core ABI for each ISA in ARCHITECTURE.md section 6.
- Argument order: `drbg`, `selection`. The callers pass the key at state offset 24 and an aligned stack word.

### Reference

- [RandomBelow](../../lean/Reference/RandomBelow.lean) reduces the low word of the EthLib SHA-256 block.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/random-below.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.RandomBelow.ARM64.equal`](../../lean/Proofs/RandomBelowARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RandomBelowARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.RandomBelow.X86_64.equal`](../../lean/Proofs/RandomBelowX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RandomBelowX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.RandomBelow.RISCV64.equal`](../../lean/Proofs/RandomBelowRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RandomBelowRISCV64Equal.lean) | Linux |

## Function `libp2p_reseed`

Mixes 32 fresh bytes into the DRBG key.

### Signature

```
libp2p_reseed(entropy, key) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entropy` | input | 32 bytes |
| `key` | state | 32 bytes |

### Returns

- Returns status 0 for every admitted pair of buffers.

### Caller must

- Provide 8-byte-aligned buffers of 32 bytes each. Keep the entropy readable and stable until return.
- Give the function exclusive read and write access to the key and private stack. Separate them from one another, the entropy, code and constants.
- Keep the key, entropy and temporary stack contents confidential. Supply fresh unpredictable entropy for the DRBG.

### Function does

- Replaces the key with SHA-256 of the entry key followed by the entropy, in memory order.

### Function never

- Changes the counter, retains either pointer, publishes a queued action or makes an OS call.

### Effects

- Updates only the key outside the private stack. No work remains pending at return.

### Limits

- The whole call needs at most 608 stack bytes on x86-64 including the caller return address, 528 on ARM64 and 576 on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_reseed`, local to its object.
- Convention: the core ABI for each ISA in ARCHITECTURE.md section 6.
- Argument order: `entropy`, `key`. The step function passes the address of its DRBG key explicitly.

### Reference

- [Reseed](../../lean/Reference/Reseed.lean) applies EthLib SHA-256 to the 64-byte concatenation.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/reseed.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.Reseed.ARM64.equal`](../../lean/Proofs/ReseedARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ReseedARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.Reseed.X86_64.equal`](../../lean/Proofs/ReseedX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ReseedX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.Reseed.RISCV64.equal`](../../lean/Proofs/ReseedRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ReseedRISCV64Equal.lean) | Linux |

## Function `libp2p_action`

Reserves a record for the current step to finish before publication.

### Signature

```
libp2p_action(actions, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `actions` | state | [ByteList](#type-bytelist) of action records |
| `request` | input | Two little-endian u64 words giving the record size in bytes and the action kind |

### Returns

- `OK` when the entire record fits.
- `BUFFER_TOO_SMALL` when there is insufficient room. The entire list remains byte-for-byte unchanged.

### Caller must

- Own the list exclusively and provide the full extent in its size header. The offset is at least 24. Both offset and used byte count are multiples of eight and their sum is at most the size.
- Provide a separate readable 16-byte request with a record size of at least 16 and a multiple of eight. Choose a kind and size suitable for the intended action.
- Keep both buffers aligned to eight bytes, live throughout the call and separate from the code, return path and callee stack. Concurrent writers must own disjoint memory.

### Function does

- Checks remaining capacity before the first write. Exact fits succeed.
- On success writes the size and kind at the previous end of the list, zeroes every remaining word of the new record and increases the count by the size.

### Function never

- Changes existing actions, the request, the list offset or the tail beyond the new record.
- Reads the old payload, publishes a record, calls another function or retains a pointer.

### Effects

- The enclosing step owns the reservation. It must complete the record before it publishes actions and must honor the step's rollback and delivery requirements. This helper performs no OS operation and transfers no resources.

### Limits

- For a record of `16 + 8n` bytes the instruction bound is `19 + 5n` on ARM64 and x86-64 and `17 + 5n` on RISC-V. The only stack access is the eight-byte return address on x86-64.
- Addresses, list dimensions and requested size are public. The address and control traces do not depend on the kind or prior payload. The timing model assumes fixed latency for the scalar data operations at the same addresses. Callers control invocation timing and publication.

### ABI

- Role: L0.
- The symbol `libp2p_action` is local to the core object. Under the section 6 core ABI, pass the two pointers in order and return a u64 status.
- Production calls use a private request slot. With the fixed offset of 24 established by `libp2p_step`, the caller recovers the successful record at the list base plus 24 plus the new count minus the request size. On failure it uses a null pointer.

### Reference

- The [action reference](../../lean/Reference/ActionReserve.lean) implements the [pinned action reservation requirements](https://github.com/bitminetech/asm-libp2p/blob/d5f3c9774165099eb3d5f04ccc0061234174c166/docs/reference/node.md#function-libp2p_action) with explicit buffer arguments. It uses the same [record format and capacity rule](../../lean/Reference/ShellEvent.lean) as event reservation. Both leaves use identical machine instructions and share the [record bounds proof](../../lean/Proofs/ShellEventReference.lean).

### Proofs

- [Libp2p.ActionReserve.X86_64.equal](../../lean/Requirements/ActionReserveX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ActionReserve.ARM64.equal](../../lean/Requirements/ActionReserveARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ActionReserve.RISCV64.equal](../../lean/Requirements/ActionReserveRISCV64Equal.lean) covers Linux.
- The loader must preserve the checked code, return path and mapping. The RISC-V profile requires ordinary user RAM and permits fetching two bytes beyond the last instruction. The [linked checker](../../verification/action/check-linked.py) binds the production and vector code independently, including each production call's frame, request slot and status handling. Caller correctness remains a separate obligation.

### Test vectors

- The [Lean vectors](../../verification/action/ReferenceVectors.lean) and [assembly vectors](../../verification/action/vectors.c) cover 4,290 combinations including empty lists, nonzero offsets and counts, exact fits, short buffers and the largest aligned u64 request.

## Function `libp2p_room`

Gives the usable action bytes beyond a caller-supplied reserve.

### Signature

```
libp2p_room(actions, reserve, room) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `actions` | Input | The fixed 24-byte header of an action [`ByteList`](#type-bytelist) |
| `reserve` | Input | u64 bytes to keep free |
| `room` | Output | u64 usable bytes |

### Returns

- `LIBP2P_OK` (0) after writing all eight result bytes.

### Caller must

- Supply the independently readable 24-byte header, eight readable reserve bytes and eight writable result bytes. Each buffer is aligned to eight bytes and encoded little-endian. The result is separate from both input regions and the code and return frame.
- Keep the borrowed input bytes stable and the output exclusive until return. Concurrent work may access disjoint memory.
- Supply and use a valid action allocation before appending actions. This query establishes the arithmetic result from the supplied header fields.

### Function does

- Stores `max(size - 24 - count - reserve, 0)` using integer arithmetic. The output action format begins at byte 24. The offset field does not enter this calculation.
- Stores zero if the size is smaller than the header, the count exceeds capacity, or the reserve is at least the remaining capacity. All u64 size, count and reserve values are defined, including overflowing mathematical sums.
- Leaves the input header and reserve unchanged. The step normally supplies its 4096-byte reserve until it emits the final WAKEUP.

### Function never

- Reads the action records or writes outside the eight result bytes.
- Makes a direct or queued action, OS call, or resource ownership transfer.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Executes one fixed instruction trace per ISA. Memory addresses depend on public ABI addresses. The result discloses only the usable byte count.

### ABI

- Role: L0.
- Symbol: `libp2p_room`, local to its object.
- Convention: core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `actions`, `reserve`, `room`.

### Reference

- [Room reference](../../lean/Reference/Room.lean) and [model](../models/room.md).

### Proofs

- `equal` checks the branchless calculation, the pointer ABI, memory ownership and every finite disjoint schedule. The statement definitions are [ARM64](../../lean/Requirements/RoomARM64Equal.lean), [x86-64](../../lean/Requirements/RoomX86_64Equal.lean) and [RV64](../../lean/Requirements/RoomRISCV64Equal.lean).

### Test vectors

- [Core action room vectors](../../tests/runner/room.c). Expected results follow this function’s sizing contract at `9e1a7853df6436bea6afc88390363b7c96e96d83`.

## Function `libp2p_action_shrink`

Makes the last action shorter.

### Signature

```
libp2p_action_shrink(action, size)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | state | [`Action`](#type-action): the last of the list |
| `size` | input | u64: a multiple of 8, at most its size |

### Function does

- Sets the size of the action and gives the bytes after it back to the list.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_action_shrink`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `action`, `size`.

## Function `libp2p_wake_at`

Brings the next wakeup forward to a time.

### Signature

```
libp2p_wake_at(deadline, time) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `deadline` | input/output | Aligned eight-byte little-endian deadline in ms |
| `time` | input | Aligned eight-byte little-endian proposed time in ms, disjoint from deadline |

### Caller must

- Lend readable, disjoint eight-byte words aligned to eight bytes and grant exclusive writes to `deadline` for the duration of the call.
- Permit disclosure of both times through branch, memory-access and instruction-count observations. Deadline values form part of the public scheduling interface.

### Function does

- Stores the proposed time when it is earlier than the deadline by unsigned comparison.
- Returns status 0.

### Function never

- Changes `time`, accesses any other data except the x86-64 return slot, calls another function or issues an OS operation.

### Limits

- Retires at most seven ARM64 instructions or six x86-64 and RISC-V instructions.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_wake_at`, local to its object.
- Convention: the core pointer ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `deadline`, `time`.
### Reference

- [Unsigned deadline minimum](../../lean/Reference/WakeAt.lean)

### Proofs

| Proof ID | Expected statement |
|---|---|
| `equal` | [ARM64](../../lean/Requirements/WakeAtARM64Equal.lean), [x86-64](../../lean/Requirements/WakeAtX86_64Equal.lean), [RISC-V](../../lean/Requirements/WakeAtRISCV64Equal.lean) |

The [model and trust inventory](../models/wake-at.md) records the entry assumptions and receipt workflow.

## Function `libp2p_slot`

Finds the slot of a live handle in a table.

### Signature

```
libp2p_slot(state, descriptor, handle, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Aligned initialized [State](#type-state) |
| `descriptor` | input | Aligned 24-byte buffer containing the table's state-relative start, count, and stride as three little-endian u64 words |
| `handle` | input | Aligned little-endian [Handle](#type-handle) buffer |
| `offset` | output | Disjoint aligned little-endian u64 buffer for the state-relative byte offset |

### Function does

- Writes the positive relative offset when the index is below the count, the generation matches, and the entry's live word is nonzero. Writes zero otherwise.
- Returns status zero for both outcomes.
- Reads the selected record's eight-byte header only after checking the index against the count.

### Limits

- The caller supplies an initialized state allocation whose extent covers the descriptor's full table. Lookup uses the descriptor of a connection, stream, peer, or pending-message table.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Calls no function and performs no OS operation.

### ABI

- Role: L0.
- Symbol: `libp2p_slot`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `descriptor`, `handle`, `offset`.

### Proofs

| Proof ID | Expected statement |
|---|---|
| `equal` | [ARM64](../../lean/Requirements/SlotARM64Equal.lean), [x86-64](../../lean/Requirements/SlotX86_64Equal.lean), [RISC-V](../../lean/Requirements/SlotRISCV64Equal.lean) |

The [model and trust inventory](../models/slot.md) records the state invariants and linked receipt workflow.

## Function `libp2p_conn`

Finds the live connection of a handle. See the [connection lookup model](../models/conn.md).

### Signature

```
libp2p_conn(state, handle, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Pointer to the initialized, aligned [State](#type-state) allocation |
| `handle` | input | Pointer to a separate aligned little-endian u64 [Handle](#type-handle) |
| `offset` | output | Pointer to a separate aligned little-endian u64 |

### Function does

- Writes the offset in State of the indexed live [Connection](connections.md#type-connection) with the requested generation.
- Writes zero when the index is out of bounds, the generation differs, or the slot is free.
- Returns status zero and preserves State and the input word.

### Function never

- Makes an OS call.

### Limits

- Uses 56 bytes of local stack on x86-64, plus two eight-byte return addresses, 48 bytes on ARM64 and 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_conn`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state, handle, offset`.

## Function `libp2p_stream`

Finds the live stream of a handle. See the [stream lookup model](../models/stream.md).

### Signature

```
libp2p_stream(state, handle, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Pointer to the initialized, aligned [State](#type-state) allocation |
| `handle` | input | Pointer to a separate aligned little-endian u64 [Handle](#type-handle) |
| `offset` | output | Pointer to a separate aligned little-endian u64 |

### Function does

- Writes the offset in State of the indexed live [Stream](streams.md#type-stream) with the requested generation.
- Writes zero when the index is out of bounds, the generation differs, or the slot is free.
- Returns status zero and preserves State and the input word.

### Function never

- Makes an OS call.

### Limits

- Uses 56 bytes of local stack on x86-64, plus two eight-byte return addresses, 48 bytes on ARM64 and 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state, handle, offset`.

## Function `libp2p_peer`

Finds the connected peer of a handle.

### Signature

```
libp2p_peer(state, handle, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Pointer to the initialized, aligned [State](#type-state) allocation |
| `handle` | input | Pointer to a separate aligned little-endian u64 [Handle](#type-handle) |
| `offset` | output | Pointer to a separate aligned little-endian u64 |

### Function does

- Writes the offset in State of the indexed [Peer](connections.md#type-peer) with the requested generation and connected state.
- Writes zero when the index is out of bounds, the generation differs, or the slot is free or disconnected.
- Returns status zero and preserves State and the input word.

### Function never

- Makes an OS call.

### Limits

- Uses 88 bytes of local stack on x86-64, plus two eight-byte return addresses, 80 bytes on ARM64 and 64 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_peer`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state, handle, offset`.

## Function `libp2p_handle`

Packs the index and generation of an existing table slot.

### Signature

```
libp2p_handle(state, input, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Initialized node-state buffer with its allocation extent known to the caller |
| `input` | input | Three little-endian u64 words containing the slot offset, table start offset, and table scale |
| `out` | output | One little-endian u64 word receiving the handle |

The buffers are disjoint and eight-byte aligned. Both offsets are relative to
`state`. The caller supplies an existing slot at an exact stride boundary
within the selected table. The table scales for connection, stream, peer, and
pending slots are respectively `0x1b1fb1fb2`, `0x1d37a6f4e`, `0x3a6f4de9c`,
and `0xaaaaaaab`.

### Function does

- Gives the slot index in the low 32 bits and the generation in the high 32 bits.
- Returns `LIBP2P_OK`.

### Function never

- Makes an OS call or changes the node state.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_handle`, local to its object.
- Argument order: `state`, `input`, `out`.

See the [verification model](../models/handle.md).

## Function `libp2p_alloc_slot`

Reserves the first free slot in a state table.

### Signature

```
libp2p_alloc_slot(request, state, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `request` | input | Three little-endian u64 words holding the table offset from the state base, the slot count and the slot stride in bytes |
| `state` | state | State buffer containing the entire table |
| `result` | output | One little-endian u64 slot offset from the state base |

### Returns

- Returns status 0. Writes zero to the result when the table is full or empty.

### Caller must

- Align all three buffers to eight bytes. Supply a positive table offset divisible by eight, a count from 0 through 1,048,576 and a stride from 8 through 1,680 divisible by eight. Provide space in state up to the offset plus count times stride without address wraparound.
- Keep the request stable. Own the table and result exclusively and keep them separate from each other, the request, code and return storage.
- Treat addresses, layout and slot occupancy as public and control access to the result and the time of invocation.

### Function does

- Reads each slot header in order until the high 32-bit in-use field is zero. Increments that slot’s low 32-bit generation modulo 2^32, sets in-use to one, clears the rest of the slot and writes the slot offset to the result.

### Function never

- Modifies another slot, retains a pointer, calls another routine or makes an OS call.

### Effects

- Updates the state and result in place. The caller publishes changes after return.

### Limits

- Executes at most 11 times the slot count plus 1,270 modeled instructions. Uses eight bytes of stack for the return address on x86-64 and no stack on ARM64 or RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_alloc_slot` uses the Section 6 core ABI. Pass request, state and result pointers in that order.

### Reference

- The [Lean reference](../../lean/Reference/AllocSlot.lean) implements the pinned [allocation rule](https://github.com/bitminetech/asm-libp2p/blob/d18cba2ca46c61a7bc710d7fc1cf146d27163d76/docs/reference/node.md#function-libp2p_alloc_slot) and [slot layouts](https://github.com/bitminetech/asm-libp2p/blob/d18cba2ca46c61a7bc710d7fc1cf146d27163d76/include/state.inc). The caller reads the two state fields into the request and converts a nonzero result to a slot pointer.

### Proofs

- `equal` covers first-vacancy selection, generation wrap, clearing, exhaustion, ABI, memory safety, termination, concurrency, trace, disclosure, timing and effects under the [model assumptions](../models/alloc-slot.md).
- [Reference vectors](../../verification/alloc-slot/ReferenceVectors.lean) and [direct vectors](../../verification/alloc-slot/vectors.c) exercise 4,112 cases across the pending, peer, stream and connection strides. They include multiple vacancies, full tables, zero capacity and generation rollover.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.AllocSlot.ARM64.equal`](../../lean/Proofs/AllocSlotARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/AllocSlotARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.AllocSlot.X86_64.equal`](../../lean/Proofs/AllocSlotX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/AllocSlotX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.AllocSlot.RISCV64.equal`](../../lean/Proofs/AllocSlotRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/AllocSlotRISCV64Equal.lean) | Linux |

## Type `Config`

The limits, keys and parameters of a node.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the config, the protocol part included |
| 8 | `key_type` | u64 | `LIBP2P_KEY_ED25519` or `LIBP2P_KEY_SECP256K1` |
| 16 | `private_key` | 32 bytes | The identity key: an Ed25519 seed, or a secp256k1 scalar big endian |
| 48 | `entropy` | 32 bytes | Fresh random bytes for the DRBG |
| 80 | `now` | u64 | Monotonic time in ms |
| 88 | `max_connections` | u64 | Connection slots, 1 to 65536 |
| 96 | `max_streams` | u64 | Stream slots, 1 to 1048576 |
| 104 | `max_peers` | u64 | Peer slots, from max_connections to 65535 |
| 112 | `max_topics` | u64 | Topic slots, 1 to 4096 |
| 120 | `heap_size` | u64 | Heap bytes: a power of 2 from 65536 to 2^40 |
| 128 | `seen_capacity` | u64 | Seen cache entries, 1 to 16777216 |
| 136 | `mcache_capacity` | u64 | Message cache entries, 1 to 1048576 |
| 144 | `pending_capacity` | u64 | Messages waiting for the application, 1 to 1048576 |
| 152 | `muxers` | u64 | Bit 0 yamux, bit 1 mplex; 1 to 3; yamux is proposed first |
| 160 | `send_window` | u64 | Bytes a connection may have with the shell, 131072 to 2^30 |
| 168 | `max_rpc` | u64 | Bytes of a gossipsub RPC, 1024 to 2^30 |
| 176 | `max_data` | u64 | Bytes of the data of a gossipsub message, at most max_rpc |
| 184 | `handshake_ms` | u64 | Time for the upgrade of a connection, 1 or more |
| 192 | `validation_ms` | u64 | Time the application has to judge a message, 1 or more |
| 200 | `stream_queue` | u64 | Bytes a stream may have queued, 65536 to 2^30 |
| 208 | `protocols` | u64 | Offset in the config of the [`ProtocolEntry`](#type-protocolentry) list |
| 216 | `protocols_count` | u64 | Entries in the list, 0 to 64 |
| 224 | `d` | u64 | gossipsub D, 1 to 64 |
| 232 | `d_low` | u64 | D_low, at most d |
| 240 | `d_high` | u64 | D_high, from d to 64 |
| 248 | `d_lazy` | u64 | D_lazy, at most 64 |
| 256 | `d_score` | u64 | D_score, at most d_high |
| 264 | `d_out` | u64 | D_out, at most d_low |
| 272 | `heartbeat_ms` | u64 | Heartbeat interval, 1 or more |
| 280 | `fanout_ttl_ms` | u64 | Fanout TTL |
| 288 | `mcache_len` | u64 | Message cache windows, 1 to 64 |
| 296 | `mcache_gossip` | u64 | Windows gossiped in IHAVE, at most mcache_len |
| 304 | `seen_ttl_ms` | u64 | Time a message ID stays seen, 1 or more |
| 312 | `prune_backoff_ms` | u64 | Backoff after a PRUNE |
| 320 | `unsub_backoff_ms` | u64 | Backoff sent when we leave a topic |
| 328 | `graft_flood_ms` | u64 | A GRAFT this soon after a PRUNE costs a second penalty |
| 336 | `flood_publish` | u64 | 1: our messages go to every subscribed peer at or above publish_threshold |
| 344 | `gossip_factor` | f64 | Share of candidates that get IHAVE |
| 352 | `max_ihave_length` | u64 | IDs in IHAVE, sent or heard per peer per heartbeat, at most 8192 |
| 360 | `max_ihave_messages` | u64 | IHAVE messages heard per peer per heartbeat |
| 368 | `iwant_followup_ms` | u64 | Time a peer has to send a message it announced |
| 376 | `retransmission` | u64 | IWANT answers per message per peer, at most 3 |
| 384 | `opportunistic_ticks` | u64 | Heartbeats between opportunistic grafts; 0 turns them off |
| 392 | `opportunistic_peers` | u64 | Peers an opportunistic graft adds |
| 400 | `scoring` | u64 | 1 turns peer scores on, 0 off |
| 408 | `gossip_threshold` | f64 | Below it, no gossip to or from the peer |
| 416 | `publish_threshold` | f64 | Below it, no flood publish to the peer |
| 424 | `graylist_threshold` | f64 | Below it, RPCs of the peer are not heard |
| 432 | `accept_px_threshold` | f64 | Kept for the config layout; peer exchange is not used |
| 440 | `opportunistic_threshold` | f64 | A mesh whose median score is below it takes better peers |
| 448 | `decay_interval_ms` | u64 | Score decay interval, 1 or more with scoring on |
| 456 | `decay_to_zero` | f64 | A counter below it after decay becomes 0 |
| 464 | `retain_score_ms` | u64 | Time the score of a gone peer is kept |
| 472 | `app_weight` | f64 | Weight of P5 |
| 480 | `ip_weight` | f64 | Weight of P6 |
| 488 | `ip_threshold` | u64 | Peers on one IP before P6 counts |
| 496 | `behaviour_weight` | f64 | Weight of P7 |
| 504 | `behaviour_threshold` | f64 | P7 counts above it |
| 512 | `behaviour_decay` | f64 | Decay factor of P7 |
| 520 | `topic_cap` | f64 | Cap of the topic part of the score; 0 or less: no cap |
| 528 | `agent_len` | u64 | Bytes of agentVersion, at most 64 |
| 536 | `agent` | 64 bytes | agentVersion of identify |
| 600 | `pv_len` | u64 | Bytes of protocolVersion, at most 32 |
| 608 | `pv` | 32 bytes | protocolVersion of identify |
| 640 | `gossipsub_v12` | u64 | 1: "/meshsub/1.2.0" is proposed first and accepted; 0: "/meshsub/1.1.0" only |
| 648 | `idontwant_threshold` | u64 | Data bytes from which a new message gets IDONTWANT; 0: none is sent |
| 656 | `dontwant_slots` | u64 | Message IDs of IDONTWANT kept for each peer, 0 to 4096; 0: IDONTWANT is not heard |
| 664 | `dontwant_ttl` | u64 | Heartbeats an ID of IDONTWANT counts, 1 or more with slots |
| 672 | `max_idontwant_messages` | u64 | IDONTWANT messages heard from a peer per heartbeat |
| 680 | `max_idontwant_length` | u64 | Message IDs taken from one IDONTWANT |
| 688 | `gossipsub_v13` | u64 | 0 or 1; 1 needs `gossipsub_v12` 1: "/meshsub/1.3.0" is proposed first and accepted |
| 696 | `partial_messages` | u64 | 0 or 1; 1 needs `gossipsub_v13` 1: the Partial Messages extension |
| 704 | `quic` | u64 | 0 off; `LIBP2P_QUIC_ON`; or `LIBP2P_QUIC_ON` + `LIBP2P_QUIC_ACCEPT` to take connections that peers dial |
| 712 | `quic_heap` | u64 | Heap bytes of the asm-quic state; asm-quic gives its range |
| 720 | `quic_idle_ms` | u64 | QUIC idle timeout (max_idle_timeout) |
| 728 | `quic_keep_alive_ms` | u64 | A QUIC PING after this quiet time; 0: none |
| 736 | `quic_max_data` | u64 | initial_max_data of a QUIC connection |
| 744 | `quic_stream_data` | u64 | initial_max_stream_data_bidi_local and _remote |
| 752 | `quic_max_streams` | u64 | initial_max_streams_bidi |
| 760 | `quic_sent` | u64 | Sent packet records of a QUIC connection |
| 768 | `quic_window` | u64 | Bytes a QUIC stream may have with asm-quic, not yet acknowledged, 65536 to 2^30 |

### Rules

- `size` is at least `LIBP2P_CFG_FIXED`.
- With protocols, `protocols` is a multiple of 8, at least `LIBP2P_CFG_FIXED`, and the list ends within `size`.
- Each ranged field holds a value in its range; a config outside them gives `LIBP2P_INVALID_CONFIG`.
- Fields with no range take any value.
- With QUIC on, `quic_window` is in its range, and the asm-quic config that `libp2p_quic_config` makes passes the checks of `quic_state_size`.


## Type `ProtocolEntry`

A protocol ID: of the config, or proposed by OPEN_STREAM.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `len` | u64 | Bytes of the ID, 1 to `LIBP2P_MAX_PROTOCOL` |
| 8 | `bytes` | 128 bytes | The ID, without a newline |

### Rules

- The ID holds no newline byte.
- An entry is `LIBP2P_PROTO_SIZE` bytes.


## Type `Tick`

The input of each step: the time and fresh random bytes.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `now` | u64 | Monotonic time in ms |
| 8 | `entropy` | 32 bytes | Fresh random bytes |
| 40 | `us` | u64 | Monotonic time in microseconds, from the same clock as `now` |
| 48 | `unix_time` | u64 | Unix time in seconds: QUIC checks the dates of certificates with it |

### Rules

- `libp2p_shell_clock` writes one.


## Type `StepResult`

How many events a step accepted.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `accepted` | u64 | Events handled, from the first |

### Rules

- The caller removes the accepted events and passes the rest again.


## Type `ByteList`

A buffer: its size, where the bytes start, and how many there are.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer, this header included |
| 8 | `offset` | u64 | Where the bytes start, from the buffer start |
| 16 | `count` | u64 | Bytes in the list |

### Rules

- `offset` + `count` is at most `size`.
- An output list gets `offset` 24 from the function that writes it.
- Event and action lists hold whole records, each a multiple of 8 bytes.


## Type `Address`

An IPv4 or IPv6 address and a TCP or UDP port.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `family` | u64 | 4 or 6 |
| 8 | `port` | u64 | TCP or UDP port |
| 16 | `ip` | 16 bytes | IPv4 in the first 4 bytes, or IPv6, in network order |

### Rules

- The port is below 65536.
- An address is `LIBP2P_ADDR_SIZE` bytes.


## Type `Handle`

A reference the application holds to a slot of the state.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `index` | u32 | The slot index |
| 4 | `generation` | u32 | The generation of the slot when the handle was made |

### Rules

- A handle stops working when its slot is freed: the generation then goes up.
- An event with a handle that no longer works does nothing.


## Type `Event`

One input of a step: a shell result or an application request.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the event, a multiple of 8 |
| 8 | `kind` | u64 | `LIBP2P_EVENT_<KIND>`, 1 to `LIBP2P_EVENT_LAST` |

### Rules

- The fields of each kind follow, as its type gives.
- An event whose size is below the fixed size of its kind is invalid.
- Shell results: ACCEPTED, CONNECTED, DIAL_FAILED, RECEIVED, SENT, CLOSED, DATAGRAM.
- Application requests: the other kinds.


## Type `Action`

One output of a step: a shell request or an application notice.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the action, a multiple of 8 |
| 8 | `kind` | u64 | `LIBP2P_ACTION_<KIND>` |

### Rules

- The fields of each kind follow, as its type gives.
- Shell requests: DIAL, ADOPT, REFUSE, SEND, CLOSE, SEND_DATAGRAM and WAKEUP.
- Application notices: the other kinds.
- Actions come in the order the node made them; WAKEUP is the last action of every step.


## Type `WakeupAction`

The time by which the next step is due.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `time` | u64 | Monotonic time in ms |

### Rules

- Kind `LIBP2P_ACTION_WAKEUP`, size `LIBP2P_ACT_WAKEUP_SIZE`.
- A step may come earlier, with events.


## Type `State`

The state of a node: one buffer that `libp2p_init` builds.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer, set by the caller |
| 8 | `version` | u64 | `LIBP2P_STATE_VERSION` |

### Rules

- Its other fields and tables are private: include/state.inc gives them.
- The data of a MESSAGE action lies in the state, at `data_off`, until the next step.
- The group, metadata and message of a PARTIAL action lie in the state, at their offsets, until the next step.
- One thread at a time uses a state.
- With QUIC on, it holds the asm-quic state, the event list for asm-quic and the action list of its last `quic_step` (`LIBP2P_QUIC_EVENTS` and `LIBP2P_QUIC_ACTIONS` bytes).


## Type `Scratch`

The work area of `libp2p_step`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer, set by the caller |

### Rules

- It holds at least `LIBP2P_SCRATCH_SIZE` bytes.
- Its contents do not carry from one step to the next.
- It holds the tick, step result and scratch of `quic_step`.


## Type `HeapBlock`

The header of a block of the heap of the state.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `order` | u32 | The block is 2^order bytes |
| 4 | `free` | u32 | 1 on a free list |
| 8 | `next` | u64 | Free list links: heap offsets, or NONE |
| 16 | `prev` | u64 | Free list link to the previous block, or NONE |

### Rules

- A block is 2^order bytes, at least 64, at a multiple of its size from the heap start.
- The usable bytes of a used block start after 16 bytes.
- A free block sits on the free list of its order.


## Test vectors

- Scenarios of [tests/runner/runner.c](../../tests/runner/runner.c): config, errors, limits, and every other scenario through `libp2p_step`.
- Expected results: the checks of each scenario, and its transcript digest, recorded on ARM64, the same on every ISA.

## Results

<!-- CI generates the tick table for each function here. -->

### `libp2p_state_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_init`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_step`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_layout`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_check_event`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_check_addr`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_event_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_event`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_free_kept`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_timers`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_copy`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_zero`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_equal`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_compare`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_hash`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_heap_alloc`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_heap_free`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_random`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_random_below`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_reseed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_action`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_action_shrink`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_wake_at`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_conn`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_peer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_handle`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_alloc_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |
