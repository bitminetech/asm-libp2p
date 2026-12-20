# gossipsub

Topics, mesh, gossip and messages.

## Contents

### Functions

- [`libp2p_peer_at`](#function-libp2p_peer_at): gives the peer slot of an index.
- [`libp2p_peer_idx`](#function-libp2p_peer_idx): gives the index of a peer slot.
- [`libp2p_topic_at`](#function-libp2p_topic_at): gives the topic slot of an index.
- [`libp2p_topic_idx`](#function-libp2p_topic_idx): gives the index of a topic slot.
- [`libp2p_pt`](#function-libp2p_pt): gives the entry of a peer in a topic.
- [`libp2p_topic_find`](#function-libp2p_topic_find): finds a topic by name.
- [`libp2p_topic_get`](#function-libp2p_topic_get): finds or takes a topic slot.
- [`libp2p_topic_tidy`](#function-libp2p_topic_tidy): frees a topic nobody uses.
- [`libp2p_gs_ready`](#function-libp2p_gs_ready): tells whether a peer takes gossipsub RPCs.
- [`libp2p_idx_find`](#function-libp2p_idx_find): finds a message ID in a hash index.
- [`libp2p_idx_add`](#function-libp2p_idx_add): adds an entry to a hash index.
- [`libp2p_idx_del`](#function-libp2p_idx_del): takes an entry out of a hash index.
- [`libp2p_seen_args`](#function-libp2p_seen_args): gives the seen cache index arguments.
- [`libp2p_seen_find`](#function-libp2p_seen_find): finds a seen message.
- [`libp2p_seen_drop_tail`](#function-libp2p_seen_drop_tail): drops the oldest seen entry.
- [`libp2p_seen_tail`](#function-libp2p_seen_tail): gives the oldest seen entry.
- [`libp2p_seen_add`](#function-libp2p_seen_add): adds a seen entry.
- [`libp2p_seen_args_keep`](#function-libp2p_seen_args_keep): gives the seen index and its slots.
- [`libp2p_seen_expire`](#function-libp2p_seen_expire): drops old seen entries.
- [`libp2p_mc_args`](#function-libp2p_mc_args): gives the message cache index arguments.
- [`libp2p_mc_find`](#function-libp2p_mc_find): finds a cached message.
- [`libp2p_mc_tail`](#function-libp2p_mc_tail): gives the oldest cached message.
- [`libp2p_mc_drop_tail`](#function-libp2p_mc_drop_tail): drops the oldest cached message.
- [`libp2p_mc_put`](#function-libp2p_mc_put): caches a message.
- [`libp2p_mc_shift`](#function-libp2p_mc_shift): drops messages of old windows.
- [`libp2p_mc_sent`](#function-libp2p_mc_sent): counts an IWANT answer.
- [`libp2p_pend`](#function-libp2p_pend): finds a pending message by handle.
- [`libp2p_pend_free`](#function-libp2p_pend_free): frees a pending message.
- [`libp2p_pend_status`](#function-libp2p_pend_status): gives MESSAGE_STATUS.
- [`libp2p_promise_add`](#function-libp2p_promise_add): records an IWANT promise.
- [`libp2p_promise_keep`](#function-libp2p_promise_keep): marks promises of a message kept.
- [`libp2p_promise_drop_peer`](#function-libp2p_promise_drop_peer): forgets the promises of a peer.
- [`libp2p_dw_ring`](#function-libp2p_dw_ring): gives the IDONTWANT ring of a peer.
- [`libp2p_dontwant`](#function-libp2p_dontwant): tells whether a peer sent IDONTWANT for a message.
- [`libp2p_gs_alloc`](#function-libp2p_gs_alloc): takes a send chunk.
- [`libp2p_gs_push`](#function-libp2p_gs_push): queues a chunk on the gossipsub stream of a peer.
- [`libp2p_pb_head`](#function-libp2p_pb_head): writes the head of a bytes field.
- [`libp2p_gs_rpc`](#function-libp2p_gs_rpc): starts a one-field RPC.
- [`libp2p_gs_send_sub`](#function-libp2p_gs_send_sub): sends one subscription change.
- [`libp2p_gs_send_ext`](#function-libp2p_gs_send_ext): sends our Extensions control message.
- [`libp2p_gs_send_partial`](#function-libp2p_gs_send_partial): sends one partial message RPC.
- [`libp2p_gs_send_msg`](#function-libp2p_gs_send_msg): sends one message.
- [`libp2p_gs_send_graft`](#function-libp2p_gs_send_graft): sends GRAFT.
- [`libp2p_gs_send_prune`](#function-libp2p_gs_send_prune): sends PRUNE.
- [`libp2p_gs_send_ids`](#function-libp2p_gs_send_ids): sends IHAVE, IWANT or IDONTWANT.
- [`libp2p_gs_idontwant`](#function-libp2p_gs_idontwant): sends IDONTWANT for a new message.
- [`libp2p_gs_announce`](#function-libp2p_gs_announce): tells every peer of a subscription change.
- [`libp2p_gossip_peer_up`](#function-libp2p_gossip_peer_up): opens our gossipsub stream to a peer.
- [`libp2p_gossip_peer_down`](#function-libp2p_gossip_peer_down): takes a peer out of gossipsub.
- [`libp2p_gossip_out_ready`](#function-libp2p_gossip_out_ready): sends our subscriptions on a new stream.
- [`libp2p_gossip_in_ready`](#function-libp2p_gossip_in_ready): notes the gossipsub stream of a peer.
- [`libp2p_gossip_rx`](#function-libp2p_gossip_rx): reads RPCs from a gossipsub stream.
- [`libp2p_rpc_handle`](#function-libp2p_rpc_handle): handles one RPC.
- [`libp2p_field_bytes`](#function-libp2p_field_bytes): finds a bytes field.
- [`libp2p_peer_topic`](#function-libp2p_peer_topic): gives PEER_TOPIC.
- [`libp2p_rpc_sub`](#function-libp2p_rpc_sub): handles one SubOpts.
- [`libp2p_rpc_msg`](#function-libp2p_rpc_msg): handles one published message.
- [`libp2p_rpc_control`](#function-libp2p_rpc_control): handles one ControlMessage.
- [`libp2p_ctl_extensions`](#function-libp2p_ctl_extensions): handles the Extensions control message.
- [`libp2p_rpc_partial`](#function-libp2p_rpc_partial): handles one PartialMessagesExtension.
- [`libp2p_backoff_secs`](#function-libp2p_backoff_secs): turns ms into whole seconds.
- [`libp2p_prune_to`](#function-libp2p_prune_to): sends PRUNE and starts a backoff.
- [`libp2p_ctl_graft`](#function-libp2p_ctl_graft): handles GRAFT.
- [`libp2p_ctl_prune`](#function-libp2p_ctl_prune): handles PRUNE.
- [`libp2p_ctl_ihave`](#function-libp2p_ctl_ihave): handles IHAVE.
- [`libp2p_ctl_iwant`](#function-libp2p_ctl_iwant): handles IWANT.
- [`libp2p_ctl_idontwant`](#function-libp2p_ctl_idontwant): handles IDONTWANT.
- [`libp2p_mesh_add`](#function-libp2p_mesh_add): adds a peer to a mesh.
- [`libp2p_mesh_remove`](#function-libp2p_mesh_remove): takes a peer out of a mesh.
- [`libp2p_candidates`](#function-libp2p_candidates): lists the peers that suit a topic.
- [`libp2p_shuffle`](#function-libp2p_shuffle): shuffles a peer list.
- [`libp2p_on_subscribe`](#function-libp2p_on_subscribe): handles SUBSCRIBE.
- [`libp2p_on_partial_subscribe`](#function-libp2p_on_partial_subscribe): handles PARTIAL_SUBSCRIBE.
- [`libp2p_subscribe`](#function-libp2p_subscribe): joins a topic.
- [`libp2p_fanout_clear_topic`](#function-libp2p_fanout_clear_topic): clears the fanout of a topic.
- [`libp2p_on_unsubscribe`](#function-libp2p_on_unsubscribe): handles UNSUBSCRIBE.
- [`libp2p_on_publish`](#function-libp2p_on_publish): handles PUBLISH.
- [`libp2p_fanout_list`](#function-libp2p_fanout_list): lists the fanout of a topic.
- [`libp2p_on_message_id`](#function-libp2p_on_message_id): handles MESSAGE_ID.
- [`libp2p_on_validation`](#function-libp2p_on_validation): handles VALIDATION.
- [`libp2p_seen_delivered`](#function-libp2p_seen_delivered): tells whether a peer delivered a message.
- [`libp2p_gossip_timers`](#function-libp2p_gossip_timers): runs the gossipsub timers.
- [`libp2p_heartbeat`](#function-libp2p_heartbeat): runs the gossipsub heartbeat.
- [`libp2p_list_score`](#function-libp2p_list_score): gives the score of a listed peer.
- [`libp2p_list_outbound`](#function-libp2p_list_outbound): tells whether a listed peer is outbound.
- [`libp2p_sort_score`](#function-libp2p_sort_score): sorts a peer list by score.
- [`libp2p_add_from_list`](#function-libp2p_add_from_list): adds the first listed peers to a mesh.
- [`libp2p_mesh_maintain`](#function-libp2p_mesh_maintain): maintains the mesh of a topic.
- [`libp2p_keep_outbound`](#function-libp2p_keep_outbound): keeps outbound peers in a shrunk mesh.
- [`libp2p_fanout_maintain`](#function-libp2p_fanout_maintain): maintains the fanout of a topic.
- [`libp2p_emit_gossip`](#function-libp2p_emit_gossip): sends IHAVE for a topic.
- [`libp2p_partial_flags`](#function-libp2p_partial_flags): gives a peer's partial flags of a topic.
- [`libp2p_wants_partial`](#function-libp2p_wants_partial): tells whether a peer gets partial messages from us.
- [`libp2p_sends_partial`](#function-libp2p_sends_partial): tells whether a peer sends us partial messages.
- [`libp2p_on_partial_peers`](#function-libp2p_on_partial_peers): handles PARTIAL_PEERS.
- [`libp2p_on_partial_send`](#function-libp2p_on_partial_send): handles PARTIAL_SEND.
- [`libp2p_on_partial_score`](#function-libp2p_on_partial_score): handles PARTIAL_SCORE.

### Types

- [`Topic`](#type-topic): the slot of one topic.
- [`PeerTopic`](#type-peertopic): the state of a peer in a topic.
- [`SeenEntry`](#type-seenentry): one message ID of the seen cache.
- [`DontWantEntry`](#type-dontwantentry): one message ID of IDONTWANT.
- [`CacheEntry`](#type-cacheentry): one message of the message cache.
- [`Pending`](#type-pending): a message waiting for the application.
- [`Promise`](#type-promise): an IWANT promise.
- [`SubscribeEvent`](#type-subscribeevent): a request to join a topic.
- [`UnsubscribeEvent`](#type-unsubscribeevent): a request to leave a topic.
- [`PublishEvent`](#type-publishevent): a message to publish.
- [`MessageIdEvent`](#type-messageidevent): the ID of a received message.
- [`ValidationEvent`](#type-validationevent): the verdict on a message.
- [`MessageAction`](#type-messageaction): a message from a peer.
- [`MessageStatusAction`](#type-messagestatusaction): what to do with a message.
- [`PublishedAction`](#type-publishedaction): a message we published went out.
- [`PartialSubscribeEvent`](#type-partialsubscribeevent): a request to join a topic with partial flags.
- [`PartialPeersEvent`](#type-partialpeersevent): a request for the partial message peers of a topic.
- [`PartialSendEvent`](#type-partialsendevent): a partial message RPC to one peer.
- [`PartialScoreEvent`](#type-partialscoreevent): the verdict on partial message data.
- [`PartialAction`](#type-partialaction): partial message data or metadata from a peer.
- [`PartialPeersAction`](#type-partialpeersaction): the partial message peers of a topic.
- [`PartialGossipAction`](#type-partialgossipaction): the gossip peers of a topic that take partial messages.
- [`PeerTopicAction`](#type-peertopicaction): a peer joined or left a topic.

### Constants

- `LIBP2P_MAX_TOPIC`: bytes of a topic.
- `LIBP2P_MAX_MSG_ID`: bytes of a message ID.
- `LIBP2P_PROMISES`: IWANT promises followed at a time.
- `LIBP2P_MAX_DELIVERERS`: peers kept for each seen message, for scores.
- `LIBP2P_PARTIAL_REQUESTS`: the partial flag: partial messages are wanted on the topic.
- `LIBP2P_PARTIAL_SUPPORTS`: the partial flag: partial messages are sent on the topic.

## Spec

- Document: [pubsub/README.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/README.md), [gossipsub-v1.0.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.0.md) and [gossipsub-v1.1.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md), [gossipsub-v1.2.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.2.md), [gossipsub-v1.3.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.3.md) and [partial-messages.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/partial-messages.md), libp2p/specs at commit c750236; [p2p-interface.md](https://github.com/ethereum/consensus-specs/blob/313cbfe561517a81eb11607fea7c6985e562eaa9/specs/phase0/p2p-interface.md), consensus-specs at commit 313cbfe; and [partial-columns/p2p-interface.md](https://github.com/ethereum/consensus-specs/blob/313cbfe561517a81eb11607fea7c6985e562eaa9/specs/fulu/partial-columns/p2p-interface.md), consensus-specs at commit 313cbfe.
- Section: the RPC, StrictNoSign messages, the mesh, fanout, gossip and the message cache (v1.0); PRUNE backoff, flood publishing, adaptive gossip, outbound mesh quotas, opportunistic grafting and extended validators (v1.1); IDONTWANT (v1.2); the Extensions control message (v1.3); the Partial Messages extension. Peer exchange is not used.
- The application encodes group IDs, parts metadata and partial messages; the library carries them and picks the peers.
- The consensus specs name gossipsub v1.1 ("/meshsub/1.1.0"); v1.2 adds "/meshsub/1.2.0", and its IDONTWANT is optional for both sides.
- The partial columns of Fulu use the Partial Messages extension of "/meshsub/1.3.0"; a peer that does not ask for partial messages gets full messages.

## Function `libp2p_peer_at`

Gives the state-relative byte offset of an indexed peer record.

### Signature

```
libp2p_peer_at(state, index, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | The well-formed portable State value |
| `index` | input | A little-endian u64 peer slot index |
| `offset` | output | A little-endian u64 state-relative byte offset |

### Caller must

- Supply 8-byte-aligned buffers. Provide the readable extent of the State from its allocation and supply a readable eight-byte index and a writable eight-byte result.
- Establish that the peer-table offset and count describe the aligned peer part of the State beyond its 2,008-byte fixed header and that the complete table fits within the State extent. The index is strictly less than that count. The peer table has at most 65,535 records, each 184 bytes wide.
- Keep both inputs stable through return. Keep the output disjoint from the inputs, code and return storage. Peers may access separately owned disjoint storage.
- Treat buffer addresses and return control as public. The table offset and index may be disclosed through the result.

### Function does

- Read the index and the peer-table offset in State bytes 1328–1335. Compute the table offset plus 184 times the index, write it to the result and return status zero. The caller-established table extent bounds the complete selected record and the arithmetic.
- Preserve all input bytes. The function reads no peer record and performs no OS action.

### Limits

The leaf allocates zero private stack bytes. An x86-64 return consumes the existing eight-byte return slot.

### ABI

- Role: L0.
- Symbol: `libp2p_peer_at`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `index`, `offset`.

### Reference

[Peer slot offset reference](../../lean/Reference/PeerAt.lean).

## Function `libp2p_peer_idx`

Gives the slot index of an existing record in the peer table.

### Signature

```
libp2p_peer_idx(state, offset, index) -> status
```

| Name | Role | Type |
|---|---|---|
| `state` | input | Well-formed [State](node.md#type-state) buffer, with its accessible extent established independently |
| `offset` | input | Aligned little-endian u64 state-relative byte offset of a [Peer](#type-peer) record |
| `index` | output | Aligned little-endian u64, disjoint from the inputs and the callee's frame |

The caller supplies an offset at the beginning of an existing 184-byte record, within the table's configured count of at most 65535. The function reads the table start and writes the result of dividing the relative displacement within that table by 184. State and input bytes are preserved. The routine returns status zero for every permitted input. Unvalidated offsets are outside its input domain.

The function performs no OS operations. Its only stack access is the existing eight-byte return word on x86-64. ARM64 and RISC-V return through their link registers.

### ABI

- Role: L0.
- Symbol: `libp2p_peer_idx`, local to its object.
- Convention: the core ABI passes the three buffer addresses in signature order and returns status in the integer result register.
- Argument order: `state`, `offset`, `index`.

[Natural-number reference](../../lean/Reference/PeerIdx.lean) · [Model and verification](../models/peer-idx.md)

## Function `libp2p_topic_at`

Gives the state-relative byte offset of an indexed topic record.

### Signature

```
libp2p_topic_at(state, index, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | The well-formed portable State value |
| `index` | input | A little-endian u64 topic slot index |
| `offset` | output | A little-endian u64 state-relative byte offset |

### Caller must

- Supply 8-byte-aligned buffers. Provide the readable extent of the State from its allocation and supply a readable eight-byte index and a writable eight-byte result.
- Establish that the topic-table offset and count describe the aligned topic part of the State beyond its 2,008-byte fixed header and that the complete table fits within the State extent. The index is strictly less than that count. The topic table has at most 4,096 records, each 456 bytes wide.
- Keep both inputs stable through return. Keep the output disjoint from the inputs, code and return storage. Peers may access separately owned disjoint storage.
- Treat buffer addresses and return control as public. The table offset and index may be disclosed through the result.

### Function does

- Read the index and the topic-table offset in State bytes 1344–1351. Compute the table offset plus 456 times the index, write it to the result and return status zero. The caller-established table extent bounds the complete selected record and the arithmetic.
- Preserve all input bytes. The function reads no topic record and performs no OS action.

### Limits

The leaf allocates zero private stack bytes. An x86-64 return consumes the existing eight-byte return slot.

### ABI

- Role: L0.
- Symbol: `libp2p_topic_at`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `index`, `offset`.

### Reference

[Peer slot offset reference](../../lean/Reference/TopicAt.lean).

## Function `libp2p_topic_idx`

Gives the slot index of an existing record in the topic table.

### Signature

```
libp2p_topic_idx(state, offset, index) -> status
```

| Name | Role | Type |
|---|---|---|
| `state` | input | Well-formed [State](node.md#type-state) buffer, with its accessible extent established independently |
| `offset` | input | Aligned little-endian u64 state-relative byte offset of a [Topic](#type-topic) record |
| `index` | output | Aligned little-endian u64, disjoint from the inputs and the callee's frame |

The caller supplies an offset at the beginning of an existing 456-byte record, within the table's configured count of at most 4096. The function reads the table start and writes the result of dividing the relative displacement within that table by 456. State and input bytes are preserved. The routine returns status zero for every permitted input. Unvalidated offsets are outside its input domain.

The function performs no OS operations. Its only stack access is the existing eight-byte return word on x86-64. ARM64 and RISC-V return through their link registers.

### ABI

- Role: L0.
- Symbol: `libp2p_topic_idx`, local to its object.
- Convention: the core ABI passes the three buffer addresses in signature order and returns status in the integer result register.
- Argument order: `state`, `offset`, `index`.

[Natural-number reference](../../lean/Reference/TopicIdx.lean) · [Model and verification](../models/topic-idx.md)

## Function `libp2p_pt`

Gives the state-relative byte offset of a peer-by-topic record.

### Signature

```
libp2p_pt(state, indices, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | 8-byte-aligned initialized State extent |
| `indices` | input | 8-byte-aligned 16-byte buffer containing little-endian u64 peer and topic slot indices, in that order |
| `result` | output | 8-byte-aligned writable buffer for one little-endian u64 offset |

### Function does

- Returns status zero and writes the relative offset of the [`PeerTopic`](#type-peertopic) record at `peer * topic_count + topic`.
- Requires both indices to be below the corresponding configured counts. Peer and topic counts are bounded by 65535 and 4096. The aligned table start follows the fixed header, and the full table of 64-byte records fits inside the independently accessible State extent without address wraparound. An empty axis admits no valid index on that axis.
- Reads the two indices and the State's configured topic count and peer-by-topic table start. The State and input buffer remain unchanged. The output word is disjoint from the State, input, executable bytes and return state. Concurrent accesses may use memory disjoint from the routine's code, State extent, index buffer, output word and return state.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_pt`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). Callers reconstruct a native address by adding the returned offset to their State address.
- Argument order: `state`, `indices`, `result`.

## Function `libp2p_topic_find`

Finds the first occupied topic with a matching hash and name.

### Signature

```
libp2p_topic_find(state, key, index) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | State buffer with the topic table |
| `key` | input | 272 bytes containing the little-endian u64 length and hash followed by a 256-byte name buffer |
| `index` | output | One little-endian u64 |

### Returns

- Returns status 0. Writes the zero-based slot index or the all-ones u64 when there is no match.

### Caller must

- Align the three buffers to eight bytes. Keep the input stable and the output exclusive and separate from input, code and return storage. Provide valid mapped ranges without wraparound.
- Supply at least 2,008 state bytes. The little-endian words at 1,344 and 1,352 give the aligned table offset and the number of slots, at most 4,096. Each 456-byte slot lies within state and contains a zero or one occupancy word at offset 0, a length at 16, a hash at 24 and a 256-byte name at 32.
- Use lengths from 0 through 256 and the hash of exactly the indicated key bytes. Treat the layout, occupancy, compared hashes, lengths and names as public. Control disclosure of the result and invocation time.

### Function does

- Scans slots in order. Skips vacant slots and lengths that differ. Compares all eight hash bytes and the complete name, stopping at the first difference. A hash collision alone cannot select a slot. A stale stored hash prevents a match.

### Function never

- Writes input, calls another function, retains a pointer or makes an OS call.

### Effects

- Writes only the eight-byte index. The caller converts a match to a topic pointer and a miss to a null pointer.

### Limits

- Executes at most 2,654 instructions per slot plus 16 instructions. Uses eight bytes of stack for the x86-64 return address and no stack on ARM64 or RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_topic_find` uses the Section 6 core ABI. Pass state, key and index pointers in that order.

### Reference

- The [Lean reference](../../lean/Reference/TopicFind.lean) implements the pinned [topic lookup rule](https://github.com/bitminetech/asm-libp2p/blob/98d328d27582e5f912cabe826e09160728c254dc/docs/reference/gossipsub.md#function-libp2p_topic_find) and [slot layout](https://github.com/bitminetech/asm-libp2p/blob/98d328d27582e5f912cabe826e09160728c254dc/include/state.inc) using EthLib byte slices and the [hash reference](../../lean/Reference/Hash.lean). Callers stage the name and invoke `libp2p_hash` before lookup. Oversized names cannot match.

### Proofs

- `equal` covers first-match selection, misses, ABI, memory safety, termination, concurrency, trace, disclosure, timing and effects under the [model assumptions](../models/topic-find.md).
- The [reference vectors](../../verification/topic-find/ReferenceVectors.lean) and [direct vectors](../../verification/topic-find/vectors.c) exercise 4,112 cases covering all supported lengths, empty and full tables, repeated matches, stale hashes and unequal names with identical stored hashes.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.TopicFind.ARM64.equal`](../../lean/Proofs/TopicFindARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/TopicFindARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.TopicFind.X86_64.equal`](../../lean/Proofs/TopicFindX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/TopicFindX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.TopicFind.RISCV64.equal`](../../lean/Proofs/TopicFindRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/TopicFindRISCV64Equal.lean) | Linux |

## Function `libp2p_topic_get`

Finds the topic slot of a name, or takes a new one.

### Signature

```
libp2p_topic_get(state, key, index) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Node buffer with an initialized [topic table](#type-topic) |
| `key` | input | 440 bytes holding the length, cached hash, name and zero fill |
| `index` | output | One little-endian u64 slot index or `NONE` |

### Returns

- Zero in every case. A full table without a match produces `NONE` in the output word.

### Caller must

- Supply three separate buffers with independently established extents, eight-byte alignment and exclusive access to the state and output until return.
- Supply the table offset at state byte 1344 and count at byte 1352. The offset is eight-byte aligned and at least 2008. The table contains at most 4096 complete 456-byte slots within the state. Each used flag is zero or one. Each stored length is at most 256.
- Write the name length and its [hash](node.md#function-libp2p_hash) as little-endian u64 words at key offsets 0 and 8. Copy zero through 256 public name bytes at offset 16 and zero the remaining bytes up to offset 440.
- Treat the name, table contents, bounds, buffer locations, invocation time and result as public. Protect the loaded code, return path and borrowed inputs for the whole call.

### Function does

- Return the first occupied slot matching length, tag and all name bytes. Leave the state unchanged on a hit.
- On a miss, take the first unused slot. Set its used word to one, clear the next word and install the key at offset 16. Write the selected slot index.
- Leave the state unchanged and write `NONE` if no slot is available. Overwrite the result independently of its initial contents.

### Function never

- Modify any other record, perform an OS operation, call another function or retain a buffer.

### Effects

- The state and index writes are the only effects. Enclosing operations own their commit and rollback obligations.

### Limits

- Own stack use is the eight-byte return address on x86-64 and zero bytes on ARM64 and RISC-V.
- For name length *n* and slot count *k*, at most `(10*(n+8)+21)*k+370` modeled instructions suffice on every ISA. No extra capacity or scratch argument is needed.

### ABI

- Role: L0.
- Local symbol `libp2p_topic_get` uses the core ABI in section 6. The arguments are pointers to `state`, `key` and `index`, in that order. The callers convert the result to a native slot address or null.

### Reference

- [Reference and trust boundary](../models/topic-get.md) and [Lean definition](../../lean/Reference/TopicGet.lean).
- The [Lean vectors](../../verification/topic-get/ReferenceVectors.lean) and [direct cases](../../verification/topic-get/vectors.c) cover every supported length, collisions, duplicate matches, earlier holes, exhaustion and allocation.

### Proofs

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.TopicGet.ARM64.equal`](../../lean/Proofs/TopicGetARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/TopicGetARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.TopicGet.X86_64.equal`](../../lean/Proofs/TopicGetX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/TopicGetX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.TopicGet.RISCV64.equal`](../../lean/Proofs/TopicGetRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/TopicGetRISCV64Equal.lean) | Linux |

## Function `libp2p_topic_tidy`

Frees a topic slot that nothing uses.

### Signature

```
libp2p_topic_tidy(topic) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `topic` | state | Pointer to the 8-byte-aligned [`Topic`](gossipsub.md#type-topic) prefix with at least 320 independently accessible bytes |

### Function does

- Clears the eight-byte little-endian `used` word when the `flags`, `peer_count`, `mesh_count` and `fanout_count` words are all zero.
- Preserves the record when any of the four words is nonzero, including when a flag bit represents partial configuration.
- Returns integer status zero for either outcome.

### Function never

- Makes an OS call.

### Limits

- The independently accessible topic prefix includes the complete flags and count words. The caller grants write access to `used` and keeps the prefix separate from code and the return frame.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_topic_tidy`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with an explicit topic state pointer and status in the ordinary integer return register.
- Argument order: `topic`.

## Function `libp2p_gs_ready`

Reports whether the outbound GossipSub stream to a peer is ready to send RPCs.

### Signature

```
libp2p_gs_ready(peer, ready) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `peer` | input | Pointer to an 8-byte-aligned [Peer](connections.md#type-peer) slot with at least 88 independently accessible readable bytes |
| `ready` | output | Pointer to a disjoint, writable, 8-byte-aligned unsigned little-endian word |

The caller derives the readable extent independently of the field values. The result word is disjoint from the borrowed peer range, code and return frame.

### Function does

- Reads the 32-bit state at offset 4. For CONNECTED (1), reads the 64-bit flags at offset 72. When bit 1 is set, reads the 64-bit outbound stream index at offset 80.
- Writes a full word of 1 when all three gates pass, including the outbound index differing from the all-ones `NONE` sentinel. Index zero is allowed. Writes a full word of 0 otherwise.
- Returns status 0 and preserves the peer and ABI-preserved state. The function performs no external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RV64.
- The state comparison and the GossipSub-open bit determine the public access path. The outbound index affects the Boolean result.

### ABI

- Role: L0.
- Symbol: `libp2p_gs_ready`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with status in the ordinary integer return register.
- Argument order: `peer`, `ready`.

## Function `libp2p_idx_find`

Finds a message ID in the seen-cache or message-cache hash index.

### Signature

```
libp2p_idx_find(state, request, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | State buffer containing the entry table and index |
| `request` | input | 80 bytes with six little-endian u64 words and a 32-byte ID buffer |
| `result` | output | One little-endian u64 |

The request words give the index offset, slot count, entry table offset, entry stride, home slot and ID length, in that order. Offsets are relative to the start of state.

### Returns

- Returns status 0 and writes the matching zero-based entry number or the all-ones u64 on a miss.

### Caller must

- Supply stable readable inputs and an exclusive writable result separate from both inputs, code and return storage. Align all buffers, offsets and the stride to eight bytes. Provide mapped ranges without address wraparound.
- Supply 1 through 33,554,432 slots, an in-bounds array of little-endian u32 cells and an in-bounds table with capacity equal to half the slot count rounded down. Use a stride of at least 40 bytes. Each occupied cell holds a valid entry number plus one. Zero marks a vacant cell. Provide at least one vacancy.
- Supply lengths from 0 through 32. An entry holds the little-endian u64 ID length at offset 0 and 32 bytes of ID storage at offset 8. Set the home slot to the [FNV-1a hash](../../lean/Reference/Hash.lean) of the indicated request bytes modulo the slot count.
- Treat the layout, probed indices, ID lengths and compared bytes as public. Control disclosure of the result and invocation time.

### Function does

- Starts at the home slot and probes consecutive cells, wrapping to slot zero. Stops at the first vacancy or the first entry whose length and ID bytes match the request exactly.

### Function never

- Changes state or the request, reads past the ID length, calls another function or makes an OS call.

### Effects

- Writes only the eight-byte result. Cache lookup converts the index to a state-relative entry offset or the sentinel to zero.

### Limits

- Executes at most 342 instructions per occupied cell plus 20 instructions. Uses eight bytes of stack for the return address on x86-64 and no stack on ARM64 or RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_idx_find` uses the Section 6 core ABI. Pass the state, request and result pointers in that order.

### Reference

- The [Lean reference](../../lean/Reference/IdxFind.lean) uses EthLib byte slices, the internal hash reference and the [pinned index lookup requirements](https://github.com/bitminetech/asm-libp2p/blob/754470340dd0b8909363665e27a853f3e879b6d8/docs/reference/gossipsub.md#function-libp2p_idx_find). The caller stages the ID and computes its home slot before calling the leaf.

### Proofs

- `equal` covers first-match and miss results, ABI, memory safety, termination, concurrency, trace, disclosure, timing and effects under the [model assumptions](../models/idx-find.md).
- The [reference vectors](../../verification/idx-find/ReferenceVectors.lean) and [direct vectors](../../verification/idx-find/vectors.c) cover 8,448 cases including empty tables, collisions, wraparound, duplicate matches and every ID length.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.IdxFind.ARM64.equal`](../../lean/Proofs/IdxFindARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/IdxFindARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.IdxFind.X86_64.equal`](../../lean/Proofs/IdxFindX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/IdxFindX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.IdxFind.RISCV64.equal`](../../lean/Proofs/IdxFindRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/IdxFindRISCV64Equal.lean) | Linux |

## Function `libp2p_idx_add`

Inserts the seen-cache or message-cache entry number in the first vacant index cell.

### Signature

```
libp2p_idx_add(index, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | state | Four-byte-aligned array of `slots` little-endian u32 cells |
| `request` | input | Eight-byte-aligned 24-byte record of three little-endian u64 words |

The request holds the slot count at offset 0, the full ID hash at offset 8 and the zero-based entry number at offset 16. Zero marks a vacant cell. A nonzero cell holds an entry number plus one.

### Returns

Returns status zero for every permitted call.

### Caller must

- Establish a readable request and an independently sized, readable and writable index of at least `4 * slots` bytes. Keep the index disjoint from the request, code and return storage.
- Supply 1 to 33,554,432 slots and an entry number below 16,777,216. Keep at least one cell vacant. The caches reserve two slots per configured entry.
- Hold exclusive access to the index through return. Keep the request stable. Concurrent calls may use disjoint storage.
- Treat the request, slot occupancy, index contents, addresses and resulting probe path as public. The caller controls invocation timing, input preparation and publication of the updated cache.

### Function does

- Reduces the hash modulo the slot count in 64 shift and conditional subtraction rounds.
- Scans forward from that remainder, wrapping at the end, and writes the entry number plus one to the first vacant cell.

### Function never

- Changes any other cell, the request or memory outside the index.
- Calls another function, invokes the OS or retains a pointer after return.

### Effects

One four-byte state update. The status and the updated index are public. There is no pending work.

### Limits

| ISA | Modeled instruction bound | Stack bytes including return address |
|---|---|---|
| x86-64 | `585 + 7 * slots` | 8 |
| ARM64 | `457 + 6 * slots` | 0 |
| RISC-V | `649 + 8 * slots` | 0 |

### ABI

- Role: L0.
- Local core leaf. The index and request pointers occupy the first and second core argument registers. The normal core status register returns zero.

### Reference

[Internal index insertion and cyclic probe order](../../lean/Reference/IdxAdd.lean) follow the cache index layout and bounds in this section and the [node configuration](node.md). The caller or embedding environment establishes the borrowing, loading, mapping, stack and ISA assumptions. The linked checks cover both call sites in `libp2p_seen_add` and `libp2p_mc_put`. The leaf proof does not establish their preconditions.

### Proofs

- [Libp2p.IdxAdd.X86_64.equal](../../lean/Requirements/IdxAddX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.IdxAdd.ARM64.equal](../../lean/Requirements/IdxAddARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.IdxAdd.RISCV64.equal](../../lean/Requirements/IdxAddRISCV64Equal.lean) covers Linux.

## Function `libp2p_idx_del`

Removes an entry from a linear-probing cache index. See the [Lean reference](../../lean/Reference/IdxDel.lean) and [models and assumptions](../models/idx-del.md).

### Signature

```
libp2p_idx_del(index, request, entries) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | state | Array of little-endian u32 cells |
| `request` | input | Three little-endian u64 words giving the cell count, zero-based entry number and entry stride in bytes |
| `entries` | input | [Seen](#type-seenentry) or [message cache](#type-cacheentry) records |

### Returns

Returns zero after the probe. An absent entry leaves the index unchanged.

### Caller must

- Supply an exclusive index separate from the inputs, return storage and code. Align all buffers and the stride to eight bytes. Supply mapped, nonwrapping extents.
- Provide 2 through 33,554,432 cells with at least one vacancy. The table capacity is half the cell count rounded down. The target and each encountered entry number must be below capacity. Each nonzero cell stores an entry number plus one.
- Use a stride of at least 40 bytes. Each entry starts with a u64 length in 0 through 32 and 32 bytes of ID storage. Keep the inputs stable throughout the call.
- Use the same [FNV-1a](../../lean/Reference/Hash.lean) home and cyclic probe order as [lookup](#function-libp2p_idx_find). Each live entry occurs once, with no vacancy between its home and its cell. Treat the layout, probed cells, ID lengths and hashes as public.

### Function does

- Start at the target ID's home. Probe cyclically until the target entry number or a vacancy is found.
- On a hit, keep a hole at that cell. Move a subsequent entry into the hole exactly when the probe from its home to its position crosses the hole. After a move, its old position becomes the hole. Clear the final hole at the first vacancy.

### Function never

- Changes an entry or request, reads beyond an ID, calls another function or makes an OS call.

### Effects

- Writes only cells in the probe run from the matching cell up to the first vacancy. The caller owns the ring and any associated data.

### Limits

- Executes at most `1000 * slots` modeled instructions.
- Uses eight bytes of stack including the return address on x86-64 and none on ARM64 or RISC-V.

### ABI

- Role: L0.
- The local symbol `libp2p_idx_del` takes pointers to the index, request and entries in that order under the core ABI.

### Proofs

The `equal` claim covers probe order, backward shifting, status, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects. CI checks the expected statements for [ARM64](../../lean/Requirements/IdxDelARM64Equal.lean) and [x86-64](../../lean/Requirements/IdxDelX86_64Equal.lean) on Linux, macOS and Windows and for [RISC-V](../../lean/Requirements/IdxDelRISCV64Equal.lean) on Linux.

## Function `libp2p_seen_args`

Gives the portable hash index metadata of the seen cache.

### Signature

```
libp2p_seen_args(state, index_offset, slots, entries_offset, stride) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Initialized [State](node.md#type-state), 8-byte aligned |

### Outputs

Four disjoint 8-byte aligned little-endian u64 buffers in this order: `index_offset`, `slots`, `entries_offset`, and `stride`. The two offsets are relative to the first byte of `state`.

### Requirements

- The independently established state extent covers its fixed fields and both initialized cache parts. The configured capacity is in 1 through 16,777,216.
- The 8-byte-aligned entries part contains capacity entries of 96 bytes. The index part immediately follows it and contains twice the capacity in 4-byte slots. Both parts fit the state extent.
- The output buffers are writable and disjoint from the complete state, code, and callee stack.

### Function does

- Reads three u64 words at state byte offsets 1384 (index offset), 1376 (capacity), and 1368 (entries offset).
- Writes those offsets, twice the capacity, and the 96-byte stride to their respective outputs, then returns status 0.
- Leaves state bytes unchanged. Lookup callers put the offsets in their own request buffers.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_seen_args`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `index_offset`, `slots`, `entries_offset`, `stride`.

## Function `libp2p_seen_find`

Finds a message ID in the seen cache.

### Signature

```
libp2p_seen_find(state, request, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | State buffer containing the entry table and index |
| `request` | input | 80 bytes with six little-endian u64 words and a 32-byte ID buffer |
| `result` | output | One little-endian u64 |

The request words give the index offset, slot count, entry table offset, entry stride, home slot and ID length, in that order. Offsets are relative to the start of state.

### Returns

- Returns status 0 and writes the state-relative offset of the first matching entry or zero on a miss.

### Caller must

- Supply stable readable inputs and an exclusive readable and writable result separate from both inputs, code and return storage. Align all buffers, offsets and the stride to eight bytes. Provide mapped ranges without address wraparound.
- Supply a seen cache with 1 through 16,777,216 entries of 96 bytes at an aligned offset of at least 2008. The index follows immediately with two little-endian u32 slots per entry. Occupied slots hold an entry number plus one. A zero slot ends the probe sequence. Supply the complete occupied prefix ending before a vacant slot.
- Reserve private stack space disjoint from inputs, result, return destination and code. Serialize calls that share mutable state.
- Supply lengths from 0 through 32. An entry holds the little-endian u64 ID length at offset 0 and 32 bytes of ID storage at offset 8. Set the home slot to the [FNV-1a hash](../../lean/Reference/Hash.lean) of the indicated request bytes modulo the slot count.
- Treat the layout, probed indices, ID lengths and compared bytes as public. Control disclosure of the result and invocation time.

### Function does

- Calls [index lookup](#function-libp2p_idx_find), which starts at the home slot and probes consecutive cells, wrapping to slot zero. Lookup stops at the first vacancy or the first entry whose length and ID bytes match the request exactly.

### Function never

- Changes state or the request, reads past the ID length, calls any other helper or makes an OS call.

### Effects

- Uses the result word for the intermediate index. Replaces a hit with the table offset plus the entry number times the stride and a miss with zero. The private stack retains spill data after return.

### Limits

- Executes at most 342 instructions per occupied cell plus 40 instructions. Uses 32 stack bytes including the nested call on each ISA, plus the incoming eight-byte return address on x86-64.

### ABI

- Role: L0.
- Local symbol `libp2p_seen_find` uses the Section 6 core ABI. Pass the state, request and result pointers in that order.

### Reference

- The [Lean reference](../../lean/Reference/SeenFind.lean) uses EthLib byte slices, the internal hash reference and the [pinned seen lookup requirements](https://github.com/bitminetech/asm-libp2p/blob/4ee5a4bd159d4da5553cd6de361ef7c1b8dd70d7/docs/reference/gossipsub.md#function-libp2p_seen_find). The caller stages the ID and computes its home slot before calling this function.

### Proofs

- `equal` includes the index callee proof and covers first-match and miss results, ABI, memory safety, termination, concurrency, trace, disclosure, timing and effects under the [model assumptions](../models/seen-find.md).
- The [reference vectors](../../verification/seen-find/ReferenceVectors.lean) and [direct vectors](../../verification/seen-find/vectors.c) cover 8,448 cases including empty tables, collisions, wraparound, duplicate matches and every ID length.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.SeenFind.ARM64.equal`](../../lean/Proofs/SeenFindARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/SeenFindARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.SeenFind.X86_64.equal`](../../lean/Proofs/SeenFindX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/SeenFindX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.SeenFind.RISCV64.equal`](../../lean/Proofs/SeenFindRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/SeenFindRISCV64Equal.lean) | Linux |

## Function `libp2p_seen_drop_tail`

Removes the oldest occupied row from the seen ring and its index.

### Signature

```
libp2p_seen_drop_tail(index, request, entries, used) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | state | Two little-endian u32 cells per ring slot |
| `request` | input | Three little-endian u64 words for cell count, victim number and stride |
| `entries` | input | Array of [seen entries](#type-seenentry) |
| `used` | state | One little-endian u64 occupancy count |

### Returns

Returns zero, including for an empty ring.

### Caller must

- Supply separate aligned, nonwrapping buffers. Give the helper exclusive read and write access to the index and count and stable read access to the inputs. Keep writable memory separate from code and return storage.
- Use a public capacity in 1 through 16,777,216. The next insertion position `head` is below capacity. The count is at most capacity. The request holds twice the capacity as the cell count and 96 as the stride.
- For a nonempty ring, supply the live victim number `(head + capacity - used) % capacity` and meet the [index deletion requirements](#function-libp2p_idx_del). The victim is present. The layout, occupancy, victim number, probed records and IDs are public.

### Function does

- Read the count. Return immediately when it is zero.
- Otherwise decrement the count and perform [index deletion](#function-libp2p_idx_del) on the oldest row. The next insertion position stays fixed.

### Function never

- Changes a row, the request or the head, releases storage, makes a call or accesses the OS.

### Effects

- Writes only the count and the index cells selected by backward shifting. The old row remains in storage outside the live ring.

### Limits

- Executes at most `5 + 1000 * slots` modeled instructions, with `slots` equal to the cell count.
- Uses eight bytes of stack including the return address on x86-64 and none on ARM64 or RISC-V.

### ABI

- Role: L0.
- The local symbol `libp2p_seen_drop_tail` takes four pointers in the order shown under the core ABI.

### Reference

The [Lean reference](../../lean/Reference/SeenDropTail.lean) combines the [ring rule](../../lean/Reference/SeenTail.lean) with [index deletion](../../lean/Reference/IdxDel.lean).

### Proofs

The `equal` claim covers the count update, inlined deletion, status, memory, ABI, termination, concurrency, public trace, timing and effects under the [model assumptions](../models/seen-drop-tail.md). The expected statements apply to [ARM64](../../lean/Requirements/SeenDropTailARM64Equal.lean) and [x86-64](../../lean/Requirements/SeenDropTailX86_64Equal.lean) on Linux, macOS and Windows and to [RISC-V](../../lean/Requirements/SeenDropTailRISCV64Equal.lean) on Linux.

## Function `libp2p_seen_tail`

Gives the offset of the oldest seen entry.

### Signature

```
libp2p_seen_tail(state, entry_offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | Input | Initialized portable State buffer |
| `entry_offset` | Output | One aligned little-endian u64 |

### Returns

- `0` for every permitted call, including an empty ring.

### Caller must

- Supply an aligned, readable State buffer with an initialized seen ring and a capacity from 1 through 16777216 entries.
- Supply a next insertion index below capacity and a used count at most capacity.
- Supply the readable State extent containing the header, the aligned 96-byte entries and the index table that follows them.
- Supply an aligned writable output word disjoint from State, code and the callee's stack.
- Serialize calls sharing State and exclude concurrent writes to the borrowed regions.

### Function does

- Reads the ring offset, capacity, head and used count at State byte offsets 1368, 1376, 1528 and 1536.
- Writes zero for an empty ring. Otherwise writes the State-relative byte offset of the oldest entry.
- Uses one masked capacity adjustment for a negative displacement from the insertion index.
- Gives the same instruction and memory-address trace for fixed argument addresses under the target timing model.

### Function never

- Writes State, accesses an entry's contents, retains a pointer or requests an external effect.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return address and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_seen_tail`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `entry_offset`.

### Reference

- [SeenTail reference](../../lean/Reference/SeenTail.lean).
- [Pinned ring layout](https://github.com/bitminetech/asm-libp2p/blob/f07c7abda5ecada758f18c98cc490d2a9115ecc6/include/state.inc) and [pinned ring operations](https://github.com/bitminetech/asm-libp2p/blob/f07c7abda5ecada758f18c98cc490d2a9115ecc6/asm/core/arm64/gossip.s).

### Proofs

- [AArch64](../../lean/Requirements/SeenTailARM64Equal.lean).
- [x86-64](../../lean/Requirements/SeenTailX86_64Equal.lean).
- [RISC-V 64](../../lean/Requirements/SeenTailRISCV64Equal.lean).

## Function `libp2p_seen_add`

Adds one message ID to the seen ring and returns its slot through the output buffer.

### Signature

```
libp2p_seen_add(state, request, entry) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input and output | Initialized [State](node.md#type-state) |
| `request` | input | 120 bytes |
| `entry` | output | One u64 slot number, zero based |

All buffers are disjoint and eight-byte aligned. The request uses little-endian u64 words except for the ID bytes.

| Offset | Field |
|---|---|
| 0 | State-relative index offset |
| 8 | Twice the ring capacity |
| 16 | FNV-1a-64 digest over the declared ID bytes |
| 24 | Current ring head |
| 32, 40, 48 | Index slot count, current head, and entry stride 96 |
| 56 | ID length from 1 through 32 |
| 64 | 32 ID bytes, zero padded |
| 96 | First observation time |
| 104 | `SS_PENDING` or `SS_VALID` |
| 112 | Topic slot as a zero-extended u32 |

### Returns

- `0` after committing the new entry and its index.

### Caller must

- Use the [seen cache layout](#function-libp2p_seen_find). Keep the head below capacity and occupancy at most capacity. Request fields must agree with state.
- Hold exclusive write access through return and keep the request stable. Keep the code, return address and private stack separate from borrowed buffers.
- For a full ring supply a [valid deletion probe](#function-libp2p_seen_drop_tail) for the oldest row. Supply [valid insertion cells](#function-libp2p_idx_add) from the index after any deletion. The index must have a vacancy at insertion.

### Function does

- If the ring is full, removes the entry at the current head from the index and decrements occupancy.
- Inserts the head into the index and writes its number to `entry`. Initializes the entire 96-byte row with the ID, time, status and topic. Clears deliverers and reserved bytes.
- Advances the head modulo capacity, increments occupancy and returns status zero.

### Function never

- Calls the OS or retains a borrowed pointer.

### Effects

- The caller may observe the updated index, row, head, occupancy and slot after return. Operation timing can reveal the probe paths and the full and wrap decisions.

### Limits

- The instruction bound is `720 + 2016 * capacity` including callees.
- Each ISA uses 48 private stack bytes including the incoming return address on x86-64. On x86-64 a nested call also uses eight bytes for its own return address.

### ABI

- Role: L0.
- Symbol: `libp2p_seen_add`, local to its object.
- The first three core arguments are the state, request and output pointers. The normal core status register returns zero.

### Reference

- The [reference](../../lean/Reference/SeenAdd.lean) composes eviction, index insertion, row initialization and publication. The [model notes](../models/seen-add.md) describe assumptions, tested cases and linked-code checks.

### Proofs

- [`Libp2p.SeenAdd.ARM64.equal`](../../lean/Proofs/SeenAddARM64Equal.lean) proves the [requirements](../../lean/Requirements/SeenAddARM64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.SeenAdd.X86_64.equal`](../../lean/Proofs/SeenAddX86_64Equal.lean) proves the [requirements](../../lean/Requirements/SeenAddX86_64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.SeenAdd.RISCV64.equal`](../../lean/Proofs/SeenAddRISCV64Equal.lean) proves the [requirements](../../lean/Requirements/SeenAddRISCV64Equal.lean) for Linux.

## Function `libp2p_seen_args_keep`

Prepares the first two request words for seen insertion.

### Signature

```
libp2p_seen_args_keep(layout, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `layout` | input | Two u64 words holding capacity and index offset |
| `result` | output | Two u64 words |

### Returns

- `0` after writing the result.

### Caller must

- Provide valid seen-cache metadata and disjoint buffers of 16 bytes aligned to eight bytes.
- Keep the source stable and hold the output exclusively through return.

### Function does

- Writes the index offset and twice the capacity to the two result words.

### Function never

- Changes the source or the hash word following the result.
- Makes an OS call or retains borrowed pointers.

### Effects

- Only the two result words are published.

### Limits

- The x86-64 stack uses eight bytes for the return address. ARM64 and RISC-V use no stack space.

### ABI

- Role: L0.
- Symbol: `libp2p_seen_args_keep`, local to its object.
- The first two core registers carry layout and result pointers. The normal core status register returns zero.

### Reference

- [Seen index layout](../../lean/Reference/SeenArgsKeep.lean)

### Proofs

- [`Libp2p.SeenArgsKeep.ARM64.equal`](../../lean/Proofs/SeenArgsKeepARM64Equal.lean) proves the [requirements](../../lean/Requirements/SeenArgsKeepARM64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.SeenArgsKeep.X86_64.equal`](../../lean/Proofs/SeenArgsKeepX86_64Equal.lean) proves the [requirements](../../lean/Requirements/SeenArgsKeepX86_64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.SeenArgsKeep.RISCV64.equal`](../../lean/Proofs/SeenArgsKeepRISCV64Equal.lean) proves the [requirements](../../lean/Requirements/SeenArgsKeepRISCV64Equal.lean) for Linux.

## Function `libp2p_seen_expire`

Removes the expired prefix of the seen ring.

### Signature

```
libp2p_seen_expire(index, request, entries, used) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | state | Two little-endian u32 cells per ring slot |
| `request` | state | Seven little-endian u64 words |
| `entries` | input | One 96-byte [seen entry](#type-seenentry) per ring slot |
| `used` | state | One little-endian u64 occupancy count |

### Returns

- Returns the unsigned 64-bit status zero.

### Caller must

- Supply four disjoint, eight-byte aligned buffers with valid extents and exclusive access for the call.
- Keep the buffers separate from code and stack storage.
- Supply the cell count, target slot, entry stride, insertion position, capacity, current time and lifetime in that order in `request`.
- Use a capacity from 1 through 16,777,216, twice that many cells and a stride of 96.
- Keep the insertion position below capacity and the occupancy at most capacity.
- Supply a well-formed ring and index that satisfy the [eviction conditions](#function-libp2p_seen_drop_tail) for each expired row.
- Treat the layout, ring metadata, timestamps, probe paths and message IDs as public.

### Function does

- Stops when the count is zero.
- Computes the oldest slot as `(head + capacity - used) % capacity`.
- Adds the lifetime to the first-seen timestamp at byte 40 modulo 2^64.
- Stops if the unsigned sum exceeds the current time.
- Otherwise records the slot in the second request word, calls [the eviction helper](#function-libp2p_seen_drop_tail) and repeats.

### Function never

- Changes the entries or the insertion position.
- Retains a pointer or makes an OS call.

### Effects

- Decrements the count and repairs the index for each eviction.
- Leaves the target word unchanged if nothing expires.

### Limits

- Executes at most `16 + (32 + 1000 * cell_count) * initial_used` modeled instructions.
- Uses 48 bytes of stack on each ISA, including the x86-64 return address.
- The nested call needs another eight bytes on x86-64.

### ABI

- Role: L0.
- The local symbol `libp2p_seen_expire` uses the core ABI.
- It takes four pointers in the order `index`, `request`, `entries`, `used`.

### Reference

- The [Lean reference](../../lean/Reference/SeenExpire.lean) iterates the eviction rule over the oldest entries first.

### Proofs

- `equal` covers the result, ABI, memory, termination, concurrency, disclosure, trace, timing and effects under the [model assumptions](../models/seen-expire.md).
- The [ARM64](../../lean/Requirements/SeenExpireARM64Equal.lean) and [x86-64](../../lean/Requirements/SeenExpireX86_64Equal.lean) statements cover Linux, Windows and macOS.
- The [RISC-V](../../lean/Requirements/SeenExpireRISCV64Equal.lean) statement covers Linux.

## Function does

- Reuses a private 32-byte metadata area for the tail offset and the eviction request and reconstructs the entry address only when the offset is nonzero.
- Drops entries from the tail while their first-seen time + `seen_ttl_ms` is not after now.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_seen_expire`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).

## Function `libp2p_mc_args`

Gives the portable hash index metadata of the message cache.

### Signature

```
libp2p_mc_args(state, index_offset, slots, entries_offset, stride) -> status
```

### Arguments

- `state` points to initialized node state, aligned to 8 bytes. The complete message-cache entry and index parts fit in that state.
- Each output points to a separate, writable 8-byte word aligned to 8 bytes. The output words are disjoint from state, code, and the callee stack.

### Outputs

- `index_offset` is the byte offset of the hash index from the start of state.
- `slots` is the number of 4-byte index slots, twice the configured message-cache capacity.
- `entries_offset` is the byte offset of the message-cache entries from the start of state.
- `stride` is the configured entry width in bytes. It includes 80 fixed bytes and two bits per peer, rounded up to 8-byte words.
- Status is zero on the initialized-state contract.

### Function does

- Reads the four message-cache layout words and leaves state bytes unchanged.
- The original callers form native addresses from the offsets when accessing their respective index slots or message entries.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_mc_args`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `index_offset`, `slots`, `entries_offset`, `stride`.

## Function `libp2p_mc_find`

Finds a message ID in the message cache.

### Signature

```
libp2p_mc_find(state, request, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | State buffer containing the entry table and index |
| `request` | input | 80 bytes with six little-endian u64 words and a 32-byte ID buffer |
| `result` | output | One little-endian u64 |

The request words give the index offset, slot count, entry table offset, entry stride, home slot and ID length, in that order. Offsets are relative to the start of state.

### Returns

- Returns status 0 and writes the state-relative offset of the first matching entry or zero on a miss.

### Caller must

- Supply stable readable inputs and an exclusive readable and writable result separate from both inputs, code and return storage. Align all buffers, offsets and the stride to eight bytes. Provide mapped ranges without address wraparound.
- Supply a message cache with 1 through 1,048,576 entries at an aligned offset of at least 2008. The stride is 80 plus eight times the number of groups of 32 peers, rounding the group count up. Configure 1 through 65,535 peers. The index follows immediately with two little-endian u32 slots per entry. Occupied slots hold an entry number plus one. A zero slot ends the probe sequence. Supply the complete occupied prefix ending before a vacant slot.
- Reserve private stack space disjoint from inputs, result, return destination and code. Serialize calls that share mutable state.
- Supply lengths from 0 through 32. An entry holds the little-endian u64 ID length at offset 0 and 32 bytes of ID storage at offset 8. Set the home slot to the [FNV-1a hash](../../lean/Reference/Hash.lean) of the indicated request bytes modulo the slot count.
- Treat the layout, probed indices, ID lengths and compared bytes as public. Control disclosure of the result and invocation time.

### Function does

- Calls [index lookup](#function-libp2p_idx_find), which starts at the home slot and probes consecutive cells, wrapping to slot zero. Lookup stops at the first vacancy or the first entry whose length and ID bytes match the request exactly.

### Function never

- Changes state or the request, reads past the ID length, calls any other helper or makes an OS call.

### Effects

- Uses the result word for the intermediate index. Replaces a hit with the table offset plus the entry number times the stride and a miss with zero. The private stack retains spill data after return.

### Limits

- Executes at most 342 instructions per occupied cell plus 40 instructions. Uses 32 stack bytes including the nested call on each ISA, plus the incoming eight-byte return address on x86-64.

### ABI

- Role: L0.
- Local symbol `libp2p_mc_find` uses the Section 6 core ABI. Pass the state, request and result pointers in that order.

### Reference

- The [Lean reference](../../lean/Reference/McFind.lean) uses EthLib byte slices, the internal hash reference and the [pinned message cache lookup requirements](https://github.com/bitminetech/asm-libp2p/blob/acc8c7cdb8e93ab049045b281cf57857c9bc3cce/docs/reference/gossipsub.md#function-libp2p_mc_find). The caller stages the ID and computes its home slot before calling this function.

### Proofs

- `equal` includes the index callee proof and covers first-match and miss results, ABI, memory safety, termination, concurrency, trace, disclosure, timing and effects under the [model assumptions](../models/mc-find.md).
- The [reference vectors](../../verification/mc-find/ReferenceVectors.lean) and [direct vectors](../../verification/mc-find/vectors.c) cover 8,448 cases including empty tables, collisions, wraparound, duplicate matches, both stride limits and every ID length.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.McFind.ARM64.equal`](../../lean/Proofs/McFindARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/McFindARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.McFind.X86_64.equal`](../../lean/Proofs/McFindX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/McFindX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.McFind.RISCV64.equal`](../../lean/Proofs/McFindRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/McFindRISCV64Equal.lean) | Linux |

## Function `libp2p_mc_tail`

Gives the offset and index of the oldest message cache entry.

### Signature

```
libp2p_mc_tail(state) -> status
Outputs: result
```

### Arguments

- `state` is the aligned read-only [State](node.md#type-state) buffer.
- `result` is an aligned writable 16-byte buffer. It holds two little-endian
  u64 values in order: the entry's byte offset from the start of State and its
  zero-based ring index. The empty result is two zero words.

### Returns

- Status `0`.

### Caller must

- Supply a well-formed message cache within the accessible State extent.
  The insertion head is below capacity, and the used count is at most
  capacity. The configured stride and capacity determine the extent of every
  entry.
- Keep the output disjoint from State, code and the callee's stack. Other
  operations may access disjoint memory during the call. The borrowed State
  and output remain protected until return.
- Treat cache geometry, head, occupancy and the result as public.

### Function does

- On a nonempty cache, gives row `(head + capacity - used) % capacity` and
  its byte offset `entries + row * stride`.
- On an empty cache, writes zero to both result words.

### Function never

- Changes State, reads a message entry, or makes a call.

### Limits

- The fixed result is 16 bytes. The x86-64 stack use includes its 8-byte
  return address. ARM64 and RISC-V need no stack space of their own.

### ABI

- Role: L0.
- Symbol: `libp2p_mc_tail`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `result`.

### Proofs

[Reference requirements and checked images](../models/mc-tail.md).

## Function `libp2p_mc_drop_tail`

Drops the oldest message cache entry and its data.

### Signature

```
libp2p_mc_drop_tail(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | in/out | Exclusive state buffer with cache, index and heap |
| `request` | input | Five little-endian u64 words, naturally aligned |

The request contains the payload offset, twice the ring capacity, the oldest slot number, the configured entry stride and the oldest row offset. The caller obtains the slot and offset from [tail lookup](#function-libp2p_mc_tail) and reads the payload offset from byte 48 of that row. The request must be separate from state and call frames.

### Returns

Returns status zero after eviction or when the ring is empty.

### Caller must

- Supply a well-formed state and a readable 40-byte request, each aligned to eight bytes and within its nonwrapping extent. Keep writes separate from code, request and return storage. Exclude interference while the helper owns the cache and heap.
- Establish the [ring layout](../../lean/Reference/McTail.lean) and bound the count by the configured capacity. On a nonempty ring, supply the live indexed victim at `(head + capacity - used) % capacity`, its exact payload offset and row offset. Satisfy the [heap](node.md#function-libp2p_heap_free) and [index](#function-libp2p_idx_del) input requirements.
- Treat layout, probe inputs, ring metadata and heap chain decisions as public.

### Function does

- Returns zero immediately for an empty ring.
- For a live oldest entry, calls [heap release](node.md#function-libp2p_heap_free) on the supplied payload. Clears the live word at row offset 72 and decrements the ring count. Calls [index deletion](#function-libp2p_idx_del) with the three interior request words, the index and the row table. Returns zero.

### Function never

- Advances the insertion position or makes an OS call.

### Effects

- Updates allocator metadata, the oldest row’s live word, the count and the probe chain. Empty rings leave the state buffer unchanged.

### Limits

- Executes at most `960 + 1000 * slots` modeled instructions including both callees, where `slots` is twice the ring capacity.
- Stack of its own is 64 bytes on x86-64 including the incoming return address, 32 bytes on ARM64 and 32 bytes on RISC-V. Each x86-64 call also pushes its own return address.

### ABI

- Role: L0.
- Local symbol `libp2p_mc_drop_tail` uses the core ABI. Pass the state pointer first and the request pointer second.

### Reference

The [Lean reference](../../lean/Reference/McDropTail.lean) composes heap release, cache retirement and index deletion.

### Proofs

The `equal` claim covers both calls, return status, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/mc-drop-tail.md). CI checks the expected statements for [ARM64](../../lean/Requirements/McDropTailARM64Equal.lean) and [x86-64](../../lean/Requirements/McDropTailX86_64Equal.lean) on Linux, macOS and Windows and for [RISC-V](../../lean/Requirements/McDropTailRISCV64Equal.lean) on Linux.

## Function `libp2p_mc_put`

Caches a message in the current heartbeat window.

### Signature

```text
libp2p_mc_put(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Writable instance with the cache, index and payload heap |
| `request` | input | 144 bytes of read-only insertion data |

The request contains little-endian u64 words except for the ID bytes.

| Offset | Field |
|---|---|
| 0 | State-relative index offset |
| 8 | Twice the ring capacity |
| 16 | FNV-1a-64 digest of the declared ID bytes |
| 24 | Current head |
| 32 | Payload offset of the oldest row when full, zero otherwise |
| 40, 48, 56 | Index slot count, head and row stride |
| 64 | State-relative offset of the head row |
| 72 | ID length from 1 through 32 |
| 80 | ID in 32 bytes with zero padding |
| 112 | Topic slot as a zero-extended u32 |
| 120, 128 | New payload offset and byte count |
| 136 | Current heartbeat count |

### Returns

- Zero after the insertion completes.

### Caller must

- Supply an instance with the [configured cache layout](#function-libp2p_mc_args), a head below capacity and occupancy at most capacity.
- Stage the ID before borrowing the state for writing.
- Keep both buffers eight-byte aligned and mutually disjoint.
- Keep the request stable and the instance exclusively writable through return.
- Keep the private stack and executable code separate from borrowed memory.
- Supply request fields matching the instance and a new payload that survives eviction.
- When full, satisfy the [eviction conditions](#function-libp2p_mc_drop_tail) for the oldest entry.
- Supply a [valid insertion probe](#function-libp2p_idx_add) with a vacancy after any eviction.

### Function does

- When full, releases the oldest payload and removes the old entry from the index.
- Inserts the head in the index.
- Writes the ID, topic, payload descriptor, window and live flag to that row.
- Clears every transmission counter in the row.
- Advances the head modulo capacity and increases occupancy up to capacity.

### Function never

- Calls the OS.
- Retains a pointer to the request.

### Effects

- The cache takes ownership of the new data block.
- Execution time and memory access patterns can reveal ring position, fullness, stride, heap operations and index probes.

### Limits

- Execution takes at most `1680 + 2016 * capacity + 4 * tx` instructions including callees. Here `tx` is the number of transmission words, from 1 through 2048.
- The function uses 32 private stack bytes per ISA, including the incoming return address on x86-64.
- Nested calls require up to 32 more bytes on ARM64 and RV64 and 72 more bytes on x86-64.

### ABI

- Role: L0.
- Symbol: `libp2p_mc_put`, local to its object.
- The core ABI passes the state pointer first and the request pointer second.
- The core status register returns zero.

### Reference

- The [reference](../../lean/Reference/McPut.lean) models the ring update and heap and index changes. The [model notes](../models/mc-put.md) list the trust assumptions.

### Proofs

- [`Libp2p.McPut.ARM64.equal`](../../lean/Proofs/McPutARM64Equal.lean) proves the [requirements](../../lean/Requirements/McPutARM64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.McPut.X86_64.equal`](../../lean/Proofs/McPutX86_64Equal.lean) proves the [requirements](../../lean/Requirements/McPutX86_64Equal.lean) for Linux, macOS and Windows.
- [`Libp2p.McPut.RISCV64.equal`](../../lean/Proofs/McPutRISCV64Equal.lean) proves the [requirements](../../lean/Requirements/McPutRISCV64Equal.lean) for Linux.

## Function `libp2p_mc_shift`

Expires the oldest message cache entries after a heartbeat.

### Signature

```text
libp2p_mc_shift(state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized library State with a message ring, index and payload heap |

### Returns

- Returns the unsigned 64-bit status zero.

### Caller must

- Provide exclusive access to a well-formed State with an independently established, eight-byte aligned extent.
- Keep State disjoint from code and the active stack.
- Use a capacity from 1 through 1,048,576 and the configured entry stride.
- Supply a head below capacity and an occupancy at most capacity.
- Meet the [eviction conditions](#function-libp2p_mc_drop_tail) at each expired row, including heap and index validity.
- Treat the ring metadata, heartbeat counts, IDs, probe paths and allocator metadata as public.

### Function does

- Stops when the ring is empty.
- Adds `mcache_len` to the oldest row's window modulo 2^64.
- Stops if the unsigned sum exceeds the heartbeat count.
- Otherwise prepares a private deletion request and calls [cache eviction](#function-libp2p_mc_drop_tail) before repeating.

### Function never

- Changes the insertion position or makes an OS call.

### Effects

- Releases each evicted payload and clears the row's live word.
- Decrements the occupancy and repairs the index for each eviction.

### Limits

- Uses 64 bytes of its own stack on each ISA, including the x86-64 return address.

### ABI

- Role: L0.
- The local symbol `libp2p_mc_shift` takes one State pointer under the core ABI.

### Reference

- The [Lean reference](../../lean/Reference/McShift.lean) checks the oldest window before each eviction and constructs the private input for [cache eviction](../../lean/Reference/McDropTail.lean).

### Proofs

- `equal` covers the result, ABI, memory, termination, concurrency, disclosure, trace, timing and effects under the [model assumptions](../models/mc-shift.md).
- The [ARM64](../../lean/Requirements/McShiftARM64Equal.lean) and [x86-64](../../lean/Requirements/McShiftX86_64Equal.lean) statements cover Linux, Windows and macOS.
- The [RISC-V](../../lean/Requirements/McShiftRISCV64Equal.lean) statement covers Linux.

## Function `libp2p_mc_sent`

Counts one IWANT answer of a message to a peer.

### Signature

```
libp2p_mc_sent(entry, query, allowed) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | state | [`CacheEntry`](#type-cacheentry) |
| `query` | input | Two aligned little-endian u64 words holding the peer slot index and configured retransmission limit |

### Outputs

- `allowed` is an aligned little-endian u64. Its value is 1 when the caller may send the message and 0 when it may not.

### Function does

- Selects one two-bit counter from the entry. The caller supplies a peer index below the configured slot count and a complete entry with room for every configured slot.
- Increments the selected counter and writes 1 when its old value is below the configured limit and below 3. Otherwise it leaves the entry unchanged and writes 0.
- Returns status 0 for both outcomes. The state and output are separate from each other and from the query.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_mc_sent`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `entry`, `query`, `allowed`.

## Function `libp2p_pend`

Finds the live pending-message slot identified by a handle.

### Signature

```
libp2p_pend(state, handle, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Initialized [Node state](node.md#type-state), aligned to eight bytes |
| `handle` | input | Eight-byte, eight-byte-aligned little-endian [handle](node.md#type-handle) |
| `offset` | output | Eight-byte, eight-byte-aligned little-endian offset relative to `state` |

The initialized state supplies the pending-table offset at byte 1424 and the
record count at byte 1432. Each record occupies 96 bytes. The state allocation
supplies the extent independently. The output does not overlap the state,
input, callee stack or code.

### Function does

- Writes zero for an out-of-range index, a mismatched generation, or a slot
  with zero state. Otherwise writes the relative offset of the live
  [pending record](#type-pending).
- Returns status zero. The caller converts a nonzero offset to a native address.

### Limits

- Stack of its own: 64 bytes on x86-64 including the return address, 48 bytes on
  ARM64, and 32 bytes on RISC-V. The called Slot routine has a separate frame.

### ABI

- Role: L0.
- Symbol: `libp2p_pend`, local to its object.
- Convention: the core buffer and status ABI for each ISA in ARCHITECTURE.md section 6.
- Argument order: `state`, `handle`, `offset`.

## Function `libp2p_pend_free`

Frees a pending message slot.

### Signature

```
libp2p_pend_free(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | [Node state](node.md#type-state) including the pending table and heap |
| `request` | input | One little-endian u64 offset from the state base to a [Pending](#type-pending) record |

### Returns

- Returns zero on completion.

### Caller must

- Supply disjoint eight-byte-aligned buffers with independently established extents, exclusive access to state and a valid stack separate from code, state and request.
- Select a complete 96-byte record at an eight-byte-aligned offset of at least 1984 before the heap. Its data word must be zero or identify an allocation owned by the slot that satisfies [heap release](node.md#function-libp2p_heap_free). Finish outstanding uses of this record and allocation before release.

### Function does

- Saves the old data word, clears the data word and the four-byte state field, then calls `libp2p_heap_free` with the saved offset. A zero offset leaves the allocator unchanged.

### Function never

- Changes the generation, other slot fields or request. Makes no OS calls and retains no pointer to the caller's request.

### Effects

- The old message handle becomes inactive. The allocator can reuse the released block. The caller protects stale contents and controls subsequent reuse.

### Limits

- Including the callee, at most 934 modeled instructions on ARM64, 941 on x86-64 and 943 on RISC-V. The total stack bounds are 32, 24 and 16 bytes respectively, including both x86-64 return addresses.
- State, request and stack addresses, slot offset and allocator metadata are public. [Model assumptions](../models/pend-free.md) describe the timing and memory profile.

### ABI

- Role: L0.
- Symbol: `libp2p_pend_free`, local to its object.
- Pass pointers to `state` and `request` in that order and return a u64 status under the section 6 core ABI.

### Reference

- The [Lean reference](../../lean/Reference/PendFree.lean) models the [pinned internal release requirement](https://github.com/bitminetech/asm-libp2p/blob/fba715387caa393cfb124aa450f5f125171891b0/docs/reference/gossipsub.md#function-libp2p_pend_free) and composes the [heap reference](../../lean/Reference/HeapFree.lean).

### Proofs

- [Libp2p.PendFree.X86_64.equal](../../lean/Requirements/PendFreeX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.PendFree.ARM64.equal](../../lean/Requirements/PendFreeARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.PendFree.RISCV64.equal](../../lean/Requirements/PendFreeRISCV64Equal.lean) covers Linux.
- The [linked checker](../../verification/pend-free/check-linked.py) checks the wrapper, heap callee and all four production call sites.

## Function `libp2p_pend_status`

Appends a MESSAGE_STATUS action for a pending message.

### Signature

```
libp2p_pend_status(actions, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `actions` | state | [ByteList](node.md#type-bytelist) of actions |
| `request` | input | Three little-endian u64 words giving MESSAGE_STATUS (17), the pending message handle and its outcome |

### Returns

- `OK` if at least 32 bytes remain. Otherwise returns `BUFFER_TOO_SMALL` with byte-for-byte list preservation.

### Caller must

- Provide the exclusively owned list at its true accessible size. The offset must be at least 24. The offset and used count must be multiples of eight and their sum must fit in the list.
- Provide a separate readable 24-byte request. Use kind 17 and the pending handle before releasing the slot. The message ID paths reuse the checked event handle for NEW or DUPLICATE. The timeout path obtains the handle from the live slot for DROPPED.
- Keep both buffers live and eight-byte aligned during the call, separate from instructions, the return path and callee stack. Allow concurrent writes only in separately owned, disjoint memory.

### Function does

- On success appends size 32, kind 17, handle and outcome in order and adds 32 to the used count. The outcome word identifies the message decision independently of the function status.

### Function never

- Changes previous records, trailing space, the request or any other header word.
- Reads old payload data, calls another function, performs an OS operation or retains a pointer.

### Effects

- The caller retains ownership of the pending slot and list. The enclosing step handles action publication, rollback and delivery.

### Limits

- At most 20 modeled instructions on ARM64 and x86-64 and 19 on RISC-V. The only stack access is the eight-byte x86-64 return address.
- List dimensions and addresses are public. The trace is independent of the handle and outcome. The model assumes fixed latency for scalar operations at the same addresses. The caller controls invocation timing and disclosure of the record.

### ABI

- Role: L0.
- The symbol `libp2p_pend_status` is local to the core object. Pass pointers to `actions` and `request` in that order and return a u64 status under the section 6 core ABI.

### Reference

- The [Lean reference](../../lean/Reference/PendStatus.lean) implements the [pinned message status action](https://github.com/bitminetech/asm-libp2p/blob/a78448ce634fb904f15402c51f9d0ab781eab94d/docs/reference/gossipsub.md#function-libp2p_pend_status). The [refinement proof](../../lean/Proofs/PendStatusReference.lean) relates the complete state update and status to the common fixed-size record writer.

### Proofs

- [Libp2p.PendStatus.X86_64.equal](../../lean/Requirements/PendStatusX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.PendStatus.ARM64.equal](../../lean/Requirements/PendStatusARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.PendStatus.RISCV64.equal](../../lean/Requirements/PendStatusRISCV64Equal.lean) covers Linux.
- The [linked checker](../../verification/pend-status/check-linked.py) binds the production and vector code and checks all three call sites. Callers remain responsible for descriptor validity and slot ownership. The loader must preserve the image, return path and ordinary RAM mapping. RISC-V permits fetching two bytes beyond the last instruction.

### Test vectors

- The [candidate reference cases](../../verification/candidates/ReferenceVectors.lean) and [assembly vectors](../../verification/candidates/vectors.c) exercise 6,482 combinations of membership, readiness, score, stride and deadline, including empty and singleton tables.
- The [score reference cases](../../verification/sort-score/ReferenceVectors.lean) and [assembly vectors](../../verification/sort-score/vectors.c) check 5,837 lists against floating-point comparisons. Cases include repeated indexes, ties, subnormals, infinities and NaNs.
- The [seen eviction reference cases](../../verification/seen-drop-tail/ReferenceVectors.lean) and [direct vectors](../../verification/seen-drop-tail/vectors.c) check empty, partial and full rings, wraparound, collisions, reinsertion, guard bytes and unchanged inputs.
- The [index deletion reference cases](../../verification/idx-del/ReferenceVectors.lean) and [direct vectors](../../verification/idx-del/vectors.c) compare gap repair with reinsertion. They cover collisions, wraparound, absent entries, non-power-of-two capacities and lengths from 0 through 32.
- The [Lean](../../verification/pend-status/ReferenceVectors.lean) and [assembly](../../verification/pend-status/vectors.c) vectors exercise 1,320 combinations of handles, outcomes, offsets, counts and capacities, including exact fits and one-byte shortages.

## Function `libp2p_promise_add`

Records the selected IWANT promise in the first free slot.

### Signature

```
libp2p_promise_add(request, table) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `request` | input | Fixed 64-byte request, aligned to eight bytes |
| `table` | state | 1,024 consecutive 56-byte promise slots, aligned to eight bytes |

The request holds little-endian u64 words for the peer index at offset 0, current time at 8 and ID length at 16. Offsets 24 through 55 hold the ID and its unused room. The final u64 at offset 56 is `iwant_followup_ms`. The IHAVE caller sets unused ID bytes to zero.

### Returns

- Returns 0 whether or not a slot is available.

### Caller must

- Supply a readable, stable request with a peer slot index distinct from the all-ones free marker and a message ID of 1 to 32 bytes.
- Own the writable table exclusively. Keep its entire extent separate from the request, code and return storage.
- Treat buffer locations and slot vacancy as public. The caller protects message IDs, peer information, deadlines and unused room, controls invocation timing and decides when to expose the updated state.

### Function does

- Checks the peer word of each slot in order until reaching the first free slot or the end.
- Writes the peer, deadline, ID length and full 32-byte ID field to a free slot. The deadline is current time plus the follow-up delay modulo 2^64.
- Leaves a full table unchanged.

### Function never

- Overwrites an occupied record, changes the request, retains a buffer or calls the OS.

### Effects

- Updates at most one promise. The caller publishes any update after return.

### Limits

- Uses only the eight-byte return address on x86-64 and no stack space on ARM64 or RISC-V.
- Bounded by 8,217 instructions on x86-64 and ARM64 and 6,167 on RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_promise_add` uses the Section 6 core ABI. Pass the request first and the table second.

### Reference

- The [Lean reference](../../lean/Reference/PromiseAdd.lean) uses the pinned [promise requirements](https://github.com/bitminetech/asm-libp2p/blob/13699494f73d68e8582b6ecbe35e66a43100e517/docs/reference/gossipsub.md#function-libp2p_promise_add), [layout](https://github.com/bitminetech/asm-libp2p/blob/13699494f73d68e8582b6ecbe35e66a43100e517/include/state.inc) and [capacity](https://github.com/bitminetech/asm-libp2p/blob/13699494f73d68e8582b6ecbe35e66a43100e517/include/libp2p.inc) for [GossipSub](https://github.com/libp2p/specs/tree/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub).

### Proofs

- `equal` covers the selected slot, contents of every write, unchanged full table, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/promise-add.md).
- [Reference vectors](../../verification/promise-add/ReferenceVectors.lean) and [direct vectors](../../verification/promise-add/vectors.c) exercise all 1,024 insertion positions and a full table with four variants each. These include multiple vacancies, deadline wraparound and both ID length limits.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.PromiseAdd.ARM64.equal`](../../lean/Proofs/PromiseAddARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PromiseAddARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PromiseAdd.X86_64.equal`](../../lean/Proofs/PromiseAddX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PromiseAddX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PromiseAdd.RISCV64.equal`](../../lean/Proofs/PromiseAddRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PromiseAddRISCV64Equal.lean) | Linux |

## Function `libp2p_promise_keep`

Retires all outstanding promises for a delivered message ID.

### Signature

```
libp2p_promise_keep(message, table) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `message` | input | Aligned 40-byte buffer containing a little-endian u64 length followed by 32 bytes of ID storage |
| `table` | state | 1,024 consecutive 56-byte [promise records](#type-promise) |

### Returns

- Returns 0 after examining the entire table, including when no record matches.

### Caller must

- Supply eight-byte aligned buffers. Keep the message stable and readable with a length of 1 to 32 bytes. Provide exclusive read and write access to the table.
- Keep the table separate from the message, executable code and return storage.
- Treat buffer locations, ID length, occupancy, length agreement and the final equality result for each compared row as public. Protect all remaining ID and record contents and control invocation timing and access to the resulting state.

### Function does

- Checks every occupied record with the same ID length. Compares every declared byte and ignores all unused ID storage.
- Sets the owner word of each matching record to the all-ones free marker regardless of its peer. Preserves every other byte.

### Function never

- Stops at the first unequal byte, modifies the message, retains either pointer, calls another function or issues an OS action.

### Effects

- Updates the table in place. The caller publishes the changes after return.

### Limits

- Executes at most 350,215 modeled instructions, including the return.
- Uses only the eight-byte return address on x86-64 and no stack space on ARM64 or RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_promise_keep` uses the Section 6 core ABI. Pass the message first and the table second.

### Reference

- The [Lean reference](../../lean/Reference/PromiseKeep.lean) uses the pinned [promise requirements](https://github.com/bitminetech/asm-libp2p/blob/62bf576a3181a96d2c259177940efd66807d4f63/docs/reference/gossipsub.md#function-libp2p_promise_keep), [record layout](https://github.com/bitminetech/asm-libp2p/blob/62bf576a3181a96d2c259177940efd66807d4f63/include/state.inc) and [capacity](https://github.com/bitminetech/asm-libp2p/blob/62bf576a3181a96d2c259177940efd66807d4f63/include/libp2p.inc) for [GossipSub](https://github.com/libp2p/specs/tree/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub).

### Proofs

- `equal` covers all matching records, every write, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/promise-keep.md).
- [Reference vectors](../../verification/promise-keep/ReferenceVectors.lean) and [direct vectors](../../verification/promise-keep/vectors.c) exercise four variants at each of the 1,024 positions. Cases include multiple matches, length mismatches, vacancies, differing padding and differences at varying ID byte positions.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.PromiseKeep.ARM64.equal`](../../lean/Proofs/PromiseKeepARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PromiseKeepARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PromiseKeep.X86_64.equal`](../../lean/Proofs/PromiseKeepX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PromiseKeepX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PromiseKeep.RISCV64.equal`](../../lean/Proofs/PromiseKeepRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PromiseKeepRISCV64Equal.lean) | Linux |

## Function `libp2p_promise_drop_peer`

Forgets the promises of a peer that left.

### Signature

```
libp2p_promise_drop_peer(state, peer) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized [State](node.md#type-state) aligned to eight bytes |
| `peer` | input | Eight-byte aligned little-endian u64 peer slot index |

### Returns

- Status zero, including when the table has no matches.

### Caller must

- Supply a valid state with a 1,024-entry promise table of 56-byte records. The aligned table offset at byte 1,440 must place the entire table after the 2,008-byte fixed header within state.
- Keep the input stable and separate from writable state. Supply exclusive access to state and a private stack. Concurrent writes may touch only disjoint storage.
- Treat code, stack and buffer addresses, the table offset and the match bit for each row as public. Protect other record contents, temporary registers and the updated state. Control invocation timing and use of the result.

### Function does

- Scans the table in order and replaces the first word of each matching record with the all-ones vacant marker.
- Preserves the peer input and every other state byte.

### Function never

- Makes an OS call, queues work or retains either buffer.

### Limits

- Uses eight bytes for the return address on x86-64 and zero stack bytes on ARM64 and RISC-V.
- Executes at most 8,200 modeled instructions on x86-64 and ARM64 and 7,174 on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_promise_drop_peer`, local to its object.
- Convention: section 6 core ABI.
- Pass the state pointer first and the peer input pointer second.

### Reference

- The [Lean reference](../../lean/Reference/PromiseDropPeer.lean) uses the [promise layout](https://github.com/bitminetech/asm-libp2p/blob/0223bb5f4e1fb4a492ae4ee29f954cbbbfef648c/include/state.inc) and [capacity](https://github.com/bitminetech/asm-libp2p/blob/0223bb5f4e1fb4a492ae4ee29f954cbbbfef648c/include/libp2p.inc) for [GossipSub](https://github.com/libp2p/specs/tree/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub).

### Proofs

- The `equal` claim covers the scan, exact memory changes, public trace, termination, ABI and disjoint concurrent writes.
- [Libp2p.PromiseDropPeer.X86_64.equal](../../lean/Requirements/PromiseDropPeerX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.PromiseDropPeer.ARM64.equal](../../lean/Requirements/PromiseDropPeerARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.PromiseDropPeer.RISCV64.equal](../../lean/Requirements/PromiseDropPeerRISCV64Equal.lean) covers Linux.

### Test vectors

- The [candidate reference cases](../../verification/candidates/ReferenceVectors.lean) and [assembly vectors](../../verification/candidates/vectors.c) exercise 6,482 combinations of membership, readiness, score, stride and deadline, including empty and singleton tables.
- The [score reference cases](../../verification/sort-score/ReferenceVectors.lean) and [assembly vectors](../../verification/sort-score/vectors.c) check 5,837 lists against floating-point comparisons. Cases include repeated indexes, ties, subnormals, infinities and NaNs.
- The [seen eviction reference cases](../../verification/seen-drop-tail/ReferenceVectors.lean) and [direct vectors](../../verification/seen-drop-tail/vectors.c) check empty, partial and full rings, wraparound, collisions, reinsertion, guard bytes and unchanged inputs.
- The [index deletion reference cases](../../verification/idx-del/ReferenceVectors.lean) and [direct vectors](../../verification/idx-del/vectors.c) compare gap repair with reinsertion. They cover collisions, wraparound, absent entries, non-power-of-two capacities and lengths from 0 through 32.
- [Lean reference vectors](../../verification/promise-drop-peer/ReferenceVectors.lean) exercise three peer values with no matches, all matches, scattered matches and either endpoint alone.
- [Assembly vectors](../../verification/promise-drop-peer/vectors.c) also check the status, untouched table bytes, input and surrounding guards at five table offsets.

## Function `libp2p_dw_ring`

Computes the relative start of a peer's IDONTWANT ring in initialized State.
See the [verification model](../models/dw-ring.md).

### Signature

```
libp2p_dw_ring(state, peer, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Initialized [Node State](node.md#type-state), aligned to eight bytes |
| `peer` | input | Eight-byte, eight-byte-aligned little-endian index below the allocated peer count |
| `offset` | output | Eight-byte, eight-byte-aligned little-endian offset relative to State |

### Function does

- Reads the configured ring capacity and the ring-table offset from State.
- Writes the offset of the peer's first [ring entry](#type-dontwantentry).
  A zero-slot configuration writes the ring-table start for every valid peer.
  The corresponding ring has zero extent.
- Returns status zero. The caller uses the relative offset with the original State base.

### Limits

- The initialized State allocation supplies the accessible extent independently.
  Each peer has 0 to 4096 ring entries, each 48 bytes. The output word is
  disjoint from State, the input, the return slot when present, and the code.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_dw_ring`, local to its object.
- Convention: the core buffer and status ABI for each ISA in ARCHITECTURE.md section 6.
- Argument order: `state`, `peer`, `offset`.

## Function `libp2p_dontwant`

Tests whether a peer recently sent IDONTWANT for a message ID.

### Signature

```
libp2p_dontwant(state, id, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Initialized node state including the IDONTWANT rings |
| `id` | input | 32-byte message ID buffer |
| `request` | input/output | Two aligned u64 words, 16 bytes in total |

| Word | Role | Value |
|---|---|---|
| 0 | input/output | Peer slot index on entry, membership result on return |
| 1 | input | Message ID length in bytes, from 1 to 32 |

### Returns

Returns status 0. Request word 0 is 1 for a match and 0 for a miss.

### Caller must

- Supply a valid peer index, the [ring layout](../../lean/Reference/DwRing.lean) and the [declared inputs](../../lean/Reference/Dontwant.lean). The ring has at most 4,096 slots per peer. An empty slot has ID length zero.
- Align all buffers to eight bytes. Hold the inputs stable and the request exclusively. Keep the request separate from the other arguments, code, stack and return storage. The ID may be part of the read-only state.

### Function does

- Examines the selected peer's [ring](#type-dontwantentry) in slot order. A slot matches when the lengths agree, the unsigned heartbeat difference modulo 2^64 is strictly less than `dontwant_ttl`, and every ID byte in the declared prefix agrees.
- Stops at the first match. An empty ring and a zero TTL both give a miss.

### Function never

- Changes the state or message ID, invokes another function or makes an OS call.

### Limits

The [model](../models/dontwant.md) bounds the instruction count by `(10 * id_length + 22) * dontwant_slots + 20`. Only x86-64 uses stack storage, eight bytes for the return address.

### ABI

- Role: L0.
- Local symbol `libp2p_dontwant` follows the core ABI in ARCHITECTURE.md section 6.
- Pass state, ID and request pointers in that order. The integer return register holds the status.

### Reference

- The [Lean reference](../../lean/Reference/Dontwant.lean) uses EthLib byte slices and the ring layout to test for a matching unexpired ID.

### Proofs

- `equal` covers the result, ABI, memory safety, bounded execution, concurrency, public trace, disclosure, timing and effects.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.Dontwant.ARM64.equal`](../../lean/Proofs/DontwantARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DontwantARM64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.Dontwant.X86_64.equal`](../../lean/Proofs/DontwantX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DontwantX86_64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.Dontwant.RISCV64.equal`](../../lean/Proofs/DontwantRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DontwantRISCV64Equal.lean) | Linux |

## Function `libp2p_gs_alloc`

Reserves and initializes a [send chunk](muxers.md#type-chunk).

### Signature

```
libp2p_gs_alloc(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Exclusive node state through the end of its heap |
| `request` | input/output | Aligned pair of u64 words holding the output chunk offset followed by the requested data length |

### Returns

- Returns status 0. The first request word receives zero if allocation fails.

### Caller must

- Establish the [heap allocation invariants](node.md#function-libp2p_heap_alloc) and the [entry conditions](../../lean/Requirements/GSAlloc.lean). Keep the request separate from state, code and return storage. Hold exclusive access and supply the full 16-byte request.
- Treat request size, addresses and allocator metadata as public. Initialize the data before sending it. Retain ownership until queueing or releasing the chunk.

### Function does

- Selects the smallest fitting block order for the requested bytes, 16 bytes of allocation header and 24 bytes of chunk metadata. Uses the first available order at least this large, splits as needed and accounts for the block.
- On success writes the state-relative chunk offset. Initializes its next link to the all-ones sentinel, length to the request size and progress to zero. The data area begins 24 bytes past the returned offset.
- On failure writes zero and leaves state unchanged, including when the requested size would overflow after adding the headers.

### Function never

- Changes the requested length, writes outside the result and specified metadata, reads a live payload, calls another function or makes an OS call.

### Effects

- Reserves one chunk on success. The data area may retain old bytes.

### Limits

- At most 34 splits and 2600 modeled instructions.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_gs_alloc`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`.

### Reference

- [Chunk allocation](../../lean/Reference/GSAlloc.lean) and [model assumptions](../models/gs-alloc.md).

### Proofs

- `equal` for [x86-64](../../lean/Proofs/GSAllocX86_64Equal.lean), [ARM64](../../lean/Proofs/GSAllocARM64Equal.lean) and [RISC-V](../../lean/Proofs/GSAllocRISCV64Equal.lean).

## Function `libp2p_gs_push`

Consumes a filled chunk by queueing it on a peer's outbound gossip stream or releasing it.

### Signature

```
libp2p_gs_push(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Exclusive node state containing the peer, streams, configuration and heap |
| `request` | in/out | Two aligned little-endian u64 words giving the state-relative offsets of a filled chunk and a [peer](connections.md#type-peer) |

### Returns

- Returns status 0. The first request word stays unchanged. The second becomes 1 if queued or 0 if released.

### Caller must

- Provide disjoint aligned buffers with independent extents and private stack space. Transfer ownership of one live unlinked allocation with room for the payload and headers.
- Establish the [entry requirements](../../lean/Requirements/GSPush.lean), including valid allocator metadata, a valid outbound stream for a ready peer, a distinct live tail if present and room in the byte counter on acceptance.

### Function does

- Requires peer state 1, the gossip flag (bit 1) and an outbound stream index other than the absent sentinel to queue a chunk.
- Accepts when ready and the current queued byte count is at most `stream_queue`. Links the chunk at the old tail or empty head, replaces the tail and adds the payload length.
- Otherwise releases the allocation with [heap free](../models/heap-free.md), including any buddy merges.

### Function never

- Reads the payload bytes, retains the request pointer or calls the OS.

### Effects

- Ownership passes to the stream queue or back to the heap before return. No asynchronous work remains.

### Limits

- At most 980 modeled instruction steps including the allocator. Total stack use including nested calls and the incoming x86-64 return address is 24 bytes on x86-64, 32 on ARM64 and 16 on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_gs_push`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`.

### Reference

- [Queue or release](../../lean/Reference/GSPush.lean) and [model assumptions](../models/gs-push.md).

### Proofs

- `equal` covers readiness, queue and heap effects, the receipt, ABI, memory, timing, traces and resource bounds for [x86-64](../../lean/Requirements/GSPushX86_64Equal.lean), [ARM64](../../lean/Requirements/GSPushARM64Equal.lean) and [RISC-V](../../lean/Requirements/GSPushRISCV64Equal.lean).
- The registered theorems are [X86_64.equal](../../lean/Proofs/GSPushX86_64Equal.lean), [ARM64.equal](../../lean/Proofs/GSPushARM64Equal.lean) and [RISCV64.equal](../../lean/Proofs/GSPushRISCV64Equal.lean) in `Libp2p.GSPush`.

## Function `libp2p_pb_head`

Writes the canonical key and length for a protobuf field of wire type 2.

### Signature

```
libp2p_pb_head(input, output) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `input` | input | 16 bytes, aligned to 8 bytes. Little-endian u64 key at offset 0 and little-endian u64 payload length at offset 8 |
| `output` | output | 48 bytes, aligned to 8 bytes. Key record at offset 0 and length record at offset 24 |

Each output record holds a little-endian u64 byte count followed by 16 bytes containing the canonical varint and zero padding.

### Returns

- `0` after both records are written.

### Caller must

- Supply the complete buffers in disjoint accessible regions, disjoint from the callee's stack and code.
- Compute the key as `(field << 3) + 2` in a u64. Copy only each record's counted bytes to the wire before the payload.

### Function does

- Writes the key and length varints and preserves the input.
- Uses the paired writer entry shared with `libp2p_mplex_header` and `libp2p_pb_varint`.

### Effects

- Writes only the 48-byte result and private stack. Makes no OS call.

### Limits

- Each varint uses at most 10 bytes.
- At most 32 private stack bytes, including a nested return address on x86-64. The incoming return address is read on x86-64.

### ABI

- Role: L0.
- Convention: The core ABI passes the input pointer first and the output pointer second and returns an unsigned 8-byte status.

### Reference

- [Pinned EthLib protobuf reference and adapter](../../lean/Reference/PBHead.lean)
- [Assembly model and receipt checks](../models/pb-head.md)

## Function `libp2p_gs_rpc`

Reserves a chunk and writes the header for a one-field RPC.

### Signature

```
libp2p_gs_rpc(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Exclusive node state through the end of its heap |
| `request` | input/output | Five aligned u64 words, 40 bytes in total |

| Word | Role | Value |
|---|---|---|
| 0 | output | Chunk offset from state, or zero |
| 1 | output | Value offset from state, or zero |
| 2 | input | Length in bytes of the field value |
| 3 | input | Field number 1 for subscriptions, 2 for publish, 3 for control or 10 for partial messages |
| 4 | output | RPC body size, excluding the outer length prefix |

### Returns

Returns status 0. Both offsets are zero if no suitable block is available. The body size is returned in either case.

### Caller must

- Establish the [entry conditions](../../lean/Requirements/GSRpc.lean), including the allocator invariants and a total encoded length that fits a u64. Provide a complete request separate from state, private stack, code and return storage.
- Keep exclusive access to state and request. Treat addresses, sizes, field numbers and allocator metadata as public.
- On success fill the value and either transfer the chunk to the outbound queue or release it.

### Function does

- Computes the RPC size and temporarily places the total encoded length in word 1 for [chunk allocation](#function-libp2p_gs_alloc).
- On success writes the length prefix, the length-delimited field key and the value length in the allocated chunk. Returns the first byte position after this header.

### Function never

- Reads or writes the field value.
- Writes a header on allocation failure.
- Calls the OS or invokes a callback.

### Limits

The [model](../models/gs-rpc.md) bounds execution including allocation by 3,000 instructions. The stack bound is 40 bytes on x86-64 including the incoming and nested return addresses, and 32 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- The local symbol `libp2p_gs_rpc` uses the core ABI in ARCHITECTURE.md section 6.
- Pass pointers to `state` and `request`, in that order. Only the status is returned in the integer result register.

### Reference

- The [Lean reference](../../lean/Reference/GSRpc.lean) combines the EthLib varint and protobuf encodings with the chunk allocator.

### Proofs

- `equal` covers allocation and header construction, ABI preservation, memory safety, termination, concurrency, the public trace, disclosure, timing and effects.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GSRpc.ARM64.equal`](../../lean/Proofs/GSRpcARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSRpcARM64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSRpc.X86_64.equal`](../../lean/Proofs/GSRpcX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSRpcX86_64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSRpc.RISCV64.equal`](../../lean/Proofs/GSRpcRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSRpcRISCV64Equal.lean) | Linux |

## Function `libp2p_gs_send_sub`

Queues one subscription change for a Gossipsub peer.

### Signature

```
libp2p_gs_send_sub(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Exclusive node state through the end of its heap |
| `request` | input/output | Ten aligned u64 words, 80 bytes in total |

| Word | Role | Value |
|---|---|---|
| 0 | scratch | Allocated chunk offset or zero on exhaustion |
| 1 | output | One on queue acceptance, zero on allocation failure or rejection |
| 2–4 | scratch | SubOpts length, field number and RPC body size |
| 5 | input | Offset of the [peer](connections.md#type-peer) from state |
| 6 | input | Offset of the [topic](#type-topic) slot from state |
| 7 | input | Subscribe (1) or unsubscribe (0) |
| 8 | input | Word 7 AND bit 2 of the topic flags, as 0 or 1 |
| 9 | input | Word 7 AND bit 3 of the topic flags, as 0 or 1 |

### Returns

Returns status 0 on every path. The caller can read the queue receipt in word 1.

### Caller must

- Establish the [input, allocator, topic, peer and queue conditions](../../lean/Requirements/GSSendSub.lean). Supply a topic name of at most 256 bytes and keep its slot outside the allocator.
- Hold exclusive access to the state and request. Separate them from one another, stack, return storage and code. Discard scratch values on return.

### Function does

- Reserves an [RPC](#function-libp2p_gs_rpc) with one SubOpts record in field 1. Allocation failure skips the copy and leaves the receipt at zero.
- Writes subscribe in field 1 and the topic ID in field 2. For subscriptions only, includes requestsPartial in field 3 and supportsSendingPartial in field 4 when the respective topic flags are set. Each included optional field is true.
- Transfers the completed chunk to [the outbound queue](#function-libp2p_gs_push), which releases it on rejection.

### Function never

- Retains ownership of a chunk on return.
- Sends bytes directly to the network, calls the OS or invokes callbacks.

### Limits

The [model](../models/gs-send-sub.md) bounds the execution including nested calls by 7,000 instructions. The stack bound is 72 bytes on x86-64 including return addresses, 64 bytes on ARM64 and 64 bytes on RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_gs_send_sub` follows the core ABI in ARCHITECTURE.md section 6.
- Pass the state and request pointers in that order. The integer result register holds the status.

### Reference

- The [Lean reference](../../lean/Reference/GSSendSub.lean) uses EthLib protobuf encodings for the topic ID and Boolean fields and composes the RPC and push references.

### Proofs

- `equal` covers the subscription flag, both optional fields, the topic copy, allocation failure and queue handling, ABI preservation, memory safety, termination, concurrency, the public trace, disclosure, timing and effects.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GSSendSub.ARM64.equal`](../../lean/Proofs/GSSendSubARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendSubARM64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendSub.X86_64.equal`](../../lean/Proofs/GSSendSubX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendSubX86_64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendSub.RISCV64.equal`](../../lean/Proofs/GSSendSubRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendSubRISCV64Equal.lean) | Linux |

## Function `libp2p_gs_send_ext`

Advertises partial message support to one Gossipsub peer.

### Signature

```
libp2p_gs_send_ext(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Exclusive node state through the end of its heap |
| `request` | input/output | Six aligned u64 words, 48 bytes in total |

| Word | Role | Value |
|---|---|---|
| 0 | scratch | Allocated chunk offset or zero on exhaustion |
| 1 | output | Queue receipt, one on acceptance and zero otherwise when enabled |
| 2–4 | scratch | Control length, field number and RPC body size |
| 5 | input | Offset of the [peer](connections.md#type-peer) from state |

### Returns

Returns status 0 on every path. When partial messages are disabled the request and state remain unchanged.

### Caller must

- Establish the [allocator, peer and queue conditions](../../lean/Requirements/GSSendExt.lean) and hold exclusive access to state and request. Keep these regions separate from one another, private stack, return storage and code.
- Treat addresses, the feature setting, allocation metadata and queue decisions as public. Discard the scratch offset after return.

### Function does

- When enabled, requests a [control RPC](#function-libp2p_gs_rpc) with a four-byte value. On allocation failure it leaves the receipt at zero.
- Writes Extensions field 6 containing partialMessages field 10 set to true. The complete record is `06 1a 04 32 02 50 01` in hexadecimal.
- Transfers the chunk to [the outbound queue](#function-libp2p_gs_push) or releases it if the queue declines it.

### Function never

- Leaves a chunk owned by the caller.
- Sends bytes to the network directly, invokes callbacks or makes OS calls.

### Limits

The [model](../models/gs-send-ext.md) bounds the execution including nested calls by 4,020 instructions and the stack by 72 bytes on x86-64 including return addresses, 64 bytes on ARM64 and 64 bytes on RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_gs_send_ext` uses the core ABI in ARCHITECTURE.md section 6.
- Pass the state and request pointers in that order. The integer result register holds the status.

### Reference

- The [Lean reference](../../lean/Reference/GSSendExt.lean) constructs the Extensions control record and applies the RPC allocation and queue references.

### Proofs

- `equal` covers the disabled, exhausted, queued and released paths, ABI preservation, memory safety, termination, concurrency, the public trace, disclosure, timing and effects.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GSSendExt.ARM64.equal`](../../lean/Proofs/GSSendExtARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendExtARM64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendExt.X86_64.equal`](../../lean/Proofs/GSSendExtX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendExtX86_64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendExt.RISCV64.equal`](../../lean/Proofs/GSSendExtRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendExtRISCV64Equal.lean) | Linux |

## Function `libp2p_gs_send_partial`

Queues one PartialMessagesExtension for a Gossipsub peer.

### Signature

```
libp2p_gs_send_partial(state, request, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Exclusive node state through the end of its heap |
| `request` | input/output | Nineteen aligned u64 words, 152 bytes in total |
| `event` | input | Aligned byte buffer containing the selected parts of a [PartialSendEvent](#type-partialsendevent) |

| Word | Role | Value |
|---|---|---|
| 0 | scratch | Allocated chunk offset or zero on exhaustion |
| 1 | output | One on queue acceptance, zero on allocation failure or rejection |
| 2–4 | scratch | Extension length, field number and RPC body size |
| 5 | input | Offset of the [peer](connections.md#type-peer) from state |
| 6–18 | input | Two to four triples of wire key, byte count and offset from event, followed by a zero key. Unused words are ignored. |

### Returns

Returns status 0 on every path. The caller can read the queue receipt in word 1.

### Caller must

- Establish the [input, allocator, peer and queue conditions](../../lean/Requirements/GSSendPartial.lean). Provide an independently sized, read-only event buffer disjoint from the state, request and stack.
- Select the topic ID and group ID first with keys 10 and 18. Include key 26 only for a requested, nonempty partial message. Include key 34 only for nonempty metadata. Supply these descriptors in order, each covering at most 2^30 bytes within the event.
- Hold exclusive access to the state and request. Separate them from one another, stack, return storage and code. Discard scratch values on return.

### Function does

- Measures the selected records and reserves an [RPC](#function-libp2p_gs_rpc) for field 10. Allocation failure skips the copies and leaves the receipt at zero.
- Encodes the topic ID, group ID, optional partial message and optional metadata as fields 1 to 4 respectively.
- Transfers the completed chunk to [the outbound queue](#function-libp2p_gs_push), which releases it on rejection.

### Function never

- Retains ownership of a chunk on return.
- Sends bytes directly to the network, calls the OS or invokes callbacks.

### Effects

The function updates the heap, queue and request synchronously. It keeps no pointer to the borrowed event.

### Limits

The [model](../models/gs-send-partial.md) bounds the execution including nested calls by 9,000 instructions plus eight per encoded extension byte. The stack bound is 72 bytes on x86-64 including return addresses, 80 bytes on ARM64 and 64 bytes on RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_gs_send_partial` follows the core ABI in ARCHITECTURE.md section 6.
- Pass the state, request and event pointers in that order. The integer result register holds the status.

### Reference

- The [Lean reference](../../lean/Reference/GSSendPartial.lean) uses the EthLib protobuf encoding for each selected field and composes the RPC and push references.

### Proofs

- `equal` covers the sizing pass, the field sequence, every varint and byte copy, allocation failure and queue handling, ABI preservation, memory safety, termination, concurrency, the public trace, disclosure, timing and effects.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GSSendPartial.ARM64.equal`](../../lean/Proofs/GSSendPartialARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendPartialARM64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendPartial.X86_64.equal`](../../lean/Proofs/GSSendPartialX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendPartialX86_64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendPartial.RISCV64.equal`](../../lean/Proofs/GSSendPartialRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendPartialRISCV64Equal.lean) | Linux |

## Function `libp2p_gs_send_msg`

Queues one StrictNoSign publication for a Gossipsub peer.

### Signature

```
libp2p_gs_send_msg(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Exclusive node state through the end of its heap |
| `request` | input/output | Nine aligned u64 words, 72 bytes in total |

| Word | Role | Value |
|---|---|---|
| 0 | scratch | Allocated chunk offset or zero on exhaustion |
| 1 | output | One on queue acceptance, zero on allocation failure or rejection |
| 2–4 | scratch | Message length, field number and RPC body size |
| 5 | input | Offset of the [peer](connections.md#type-peer) from state |
| 6 | input | Offset of the [topic](#type-topic) slot from state |
| 7 | input | Byte length of the message data |
| 8 | input | Offset of the message data from state |

### Returns

Returns status 0 on every path. The caller can read the queue receipt in word 1.

### Caller must

- Establish the [input, allocator, topic, peer and queue conditions](../../lean/Requirements/GSSendMsg.lean). Supply a topic name of at most 256 bytes and keep its slot outside the allocator.
- Supply at most 2^30 bytes of message data within the state. Keep the source unchanged through successful allocation and separate from the message destination.
- Hold exclusive access to the state and request. Separate them from one another, stack, return storage and code. Discard scratch values on return.

### Function does

- Reserves an [RPC](#function-libp2p_gs_rpc) with one Message in field 2. Allocation failure skips both copies and leaves the receipt at zero.
- Writes data in field 2 and the topic ID in field 4. StrictNoSign omits the sender, sequence number, signature and key.
- Transfers the completed chunk to [the outbound queue](#function-libp2p_gs_push), which releases it on rejection.

### Function never

- Retains ownership of a chunk on return.
- Sends bytes directly to the network, calls the OS or invokes callbacks.

### Limits

The [model](../models/gs-send-msg.md) bounds the execution including nested calls by 7,000 instructions plus eight per byte of message data. The stack bound is 72 bytes on x86-64 including return addresses, 64 bytes on ARM64 and 64 bytes on RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_gs_send_msg` follows the core ABI in ARCHITECTURE.md section 6.
- Pass the state and request pointers in that order. The integer result register holds the status.

### Reference

- The [Lean reference](../../lean/Reference/GSSendMsg.lean) uses the EthLib protobuf encoding for both length-delimited fields and composes the RPC and push references.

### Proofs

- `equal` covers both protobuf lengths, both byte copies, allocation failure and queue handling, ABI preservation, memory safety, termination, concurrency, the public trace, disclosure, timing and effects.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GSSendMsg.ARM64.equal`](../../lean/Proofs/GSSendMsgARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendMsgARM64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendMsg.X86_64.equal`](../../lean/Proofs/GSSendMsgX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendMsgX86_64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendMsg.RISCV64.equal`](../../lean/Proofs/GSSendMsgRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendMsgRISCV64Equal.lean) | Linux |

## Function `libp2p_gs_send_graft`

Queues one GRAFT control message for a Gossipsub peer.

### Signature

```
libp2p_gs_send_graft(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Exclusive node state through the end of its heap |
| `request` | input/output | Eight aligned u64 words, 64 bytes in total |

| Word | Role | Value |
|---|---|---|
| 0 | scratch | Allocated chunk offset or zero on exhaustion |
| 1 | output | One on queue acceptance, zero on allocation failure or rejection |
| 2–4 | scratch | Control length, field number and RPC body size |
| 5 | input | Offset of the [peer](connections.md#type-peer) from state |
| 6 | input | Offset of the [topic](#type-topic) slot from state |
| 7 | scratch | Size in bytes of the encoded ControlGraft |

### Returns

Returns status 0 on every path. The caller can read the queue receipt in word 1.

### Caller must

- Establish the [input, allocator, topic, peer and queue conditions](../../lean/Requirements/GSSendGraft.lean). Supply a topic name of at most 256 bytes and keep its slot outside the allocator.
- Hold exclusive access to the state and request. Separate them from one another, stack, return storage and code. Discard scratch values on return.

### Function does

- Measures ControlGraft and its enclosing control record, then reserves a [control RPC](#function-libp2p_gs_rpc). Allocation failure skips the copy and leaves the receipt at zero.
- Encodes field 3 of ControlMessage containing one ControlGraft. Its field 1 holds the topic ID bytes.
- Transfers the completed chunk to [the outbound queue](#function-libp2p_gs_push), which releases it on rejection.

### Function never

- Retains ownership of a chunk on return.
- Sends bytes directly to the network, calls the OS or invokes callbacks.

### Limits

The [model](../models/gs-send-graft.md) bounds the execution including nested calls by 7,000 instructions. The stack bound is 72 bytes on x86-64 including return addresses, 64 bytes on ARM64 and 64 bytes on RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_gs_send_graft` follows the core ABI in ARCHITECTURE.md section 6.
- Pass the state and request pointers in that order. The integer result register holds the status.

### Reference

- The [Lean reference](../../lean/Reference/GSSendGraft.lean) uses the EthLib protobuf encoding for the two nested records and composes the RPC and push references.

### Proofs

- `equal` covers both nested protobuf lengths, the topic copy, allocation failure and queue handling, ABI preservation, memory safety, termination, concurrency, the public trace, disclosure, timing and effects.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GSSendGraft.ARM64.equal`](../../lean/Proofs/GSSendGraftARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendGraftARM64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendGraft.X86_64.equal`](../../lean/Proofs/GSSendGraftX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendGraftX86_64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendGraft.RISCV64.equal`](../../lean/Proofs/GSSendGraftRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendGraftRISCV64Equal.lean) | Linux |

## Function `libp2p_gs_send_prune`

Queues one PRUNE control message for a Gossipsub peer.

### Signature

```
libp2p_gs_send_prune(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Exclusive node state through the end of its heap |
| `request` | input/output | Nine aligned u64 words, 72 bytes in total |

| Word | Role | Value |
|---|---|---|
| 0 | scratch | Allocated chunk offset or zero on exhaustion |
| 1 | output | One on queue acceptance, zero on allocation failure or rejection |
| 2–4 | scratch | Control length, field number and RPC body size |
| 5 | input | Offset of the [peer](connections.md#type-peer) from state |
| 6 | input | Offset of the [topic](#type-topic) slot from state |
| 7 | scratch | Size in bytes of the encoded ControlPrune |
| 8 | input | Backoff in whole seconds, unsigned u64 |

### Returns

Returns status 0 on every path. The caller can read the queue receipt in word 1.

### Caller must

- Establish the [input, allocator, topic, peer and queue conditions](../../lean/Requirements/GSSendPrune.lean). Supply a topic name of at most 256 bytes and keep its slot outside the allocator.
- Hold exclusive access to the state and request. Separate them from one another, stack, return storage and code. Discard scratch values on return.

### Function does

- Measures ControlPrune and its enclosing control record, then reserves a [control RPC](#function-libp2p_gs_rpc). Allocation failure skips the copy and leaves the receipt at zero.
- Encodes field 4 of ControlMessage containing one ControlPrune. Field 1 holds the topic ID bytes and field 3 holds the unsigned backoff. No peers are included.
- Transfers the completed chunk to [the outbound queue](#function-libp2p_gs_push), which releases it on rejection.

### Function never

- Retains ownership of a chunk on return.
- Sends bytes directly to the network, calls the OS or invokes callbacks.

### Limits

The [model](../models/gs-send-prune.md) bounds the execution including nested calls by 7,000 instructions. The stack bound is 72 bytes on x86-64 including return addresses, 64 bytes on ARM64 and 64 bytes on RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_gs_send_prune` follows the core ABI in ARCHITECTURE.md section 6.
- Pass the state and request pointers in that order. The integer result register holds the status.

### Reference

- The [Lean reference](../../lean/Reference/GSSendPrune.lean) uses the EthLib protobuf encoding for the two nested records and composes the RPC and push references.

### Proofs

- `equal` covers the backoff varint, both nested protobuf lengths, the topic copy, allocation failure and queue handling, ABI preservation, memory safety, termination, concurrency, the public trace, disclosure, timing and effects.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GSSendPrune.ARM64.equal`](../../lean/Proofs/GSSendPruneARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendPruneARM64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendPrune.X86_64.equal`](../../lean/Proofs/GSSendPruneX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendPruneX86_64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendPrune.RISCV64.equal`](../../lean/Proofs/GSSendPruneRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendPruneRISCV64Equal.lean) | Linux |

## Function `libp2p_gs_send_ids`

Queues a control message containing one IHAVE, IWANT or IDONTWANT.

### Signature

```
libp2p_gs_send_ids(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | Node state including the heap, peer, queue and source slices |
| `request` | State | Fixed array of 24,589 aligned little-endian u64 words, 196,712 bytes |

| Words | Meaning |
|---|---|
| 0 | RPC chunk offset, zero on allocation failure |
| 1 | Queue receipt, one on acceptance and zero otherwise |
| 2–4 | Control payload length, RPC field number 3 and RPC body size |
| 5 | Peer offset from the state base |
| 6–8 | Control key 10, 18 or 42, encoded inner length and zero |
| 9–24,588 | Up to 8,193 triples of key, byte length and state offset, followed by a zero key. Later words are ignored. |

### Returns

Status is zero. The caller reads the receipt in word 1 and discards the workspace in words 0 and 2–4.

### Caller must

- Supply [valid descriptors and allocation and queue metadata](../../lean/Requirements/GSSendIds.lean). Set the inner length to the sum of the encoded fields, including keys and length prefixes.
- Supply an IHAVE topic of up to 256 bytes with key 10 followed by IDs with key 18. For IWANT and IDONTWANT supply only IDs with key 10. Supply 1 to 8,192 IDs of 1 to 32 bytes each.
- Use nonzero state offsets for the source slices. Keep the bytes live through allocation and separate them from the destination payload. Give the function exclusive access to state and request and keep both disjoint from each other, code and stack.

### Function does

- Computes the size of the control envelope, then [reserves the RPC](#function-libp2p_gs_rpc) for field 3. On exhaustion it skips encoding and publication.
- Emits the control header followed by the selected topic and IDs in order using protobuf length-delimited fields.
- Transfers the chunk to [the queue](#function-libp2p_gs_push), which releases the chunk on rejection.

### Function never

- Reads ID data from a native pointer embedded in a portable value.
- Retains a borrowed pointer or ownership of a chunk after returning.
- Performs OS calls or invokes callbacks.

### Effects

The function updates the request, heap and queue synchronously. It produces no external actions.

### Limits

The [model](../models/gs-send-ids.md) bounds execution including callees by 1,000,000 instructions plus eight per encoded control byte. The stack bound is 72 bytes on x86-64 including return addresses, 80 bytes on ARM64 and 64 bytes on RISC-V.

### ABI

- Role: L0.
- The local symbol `libp2p_gs_send_ids` follows the core ABI in ARCHITECTURE.md section 6.
- Pass state and request pointers in order. The integer result register holds the status.

### Reference

- The [Lean reference](../../lean/Reference/GSSendIds.lean) uses EthLib protobuf headers for the control envelope and its fields, RPC reservation and queue publication.

### Proofs

- `equal` covers the envelope, ordered field encoding and copies, allocation failure, acceptance and rejection, ABI preservation, memory safety, termination, concurrency, public traces, disclosure, timing and effects.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GSSendIds.ARM64.equal`](../../lean/Proofs/GSSendIdsARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendIdsARM64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendIds.X86_64.equal`](../../lean/Proofs/GSSendIdsX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendIdsX86_64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.GSSendIds.RISCV64.equal`](../../lean/Proofs/GSSendIdsRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSSendIdsRISCV64Equal.lean) | Linux |

## Function `libp2p_gs_idontwant`

Offers a one-ID control message to eligible peers in a topic mesh.

### Signature

```
libp2p_gs_idontwant(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized node state |
| `request` | state | 196,760-byte dispatch record in the caller's scratch space |

The first 48 bytes hold six little-endian u64 words. Offsets 0 and 8 hold the message data length and the sender's peer offset. Offsets 16 and 24 hold the first subscription offset for the topic and the row stride. Offset 32 holds 16 when partial messaging is enabled and the topic requests partial messages, otherwise zero. The word at 40 is unused. All offsets into state are relative to its base.

Offset 48 begins a 196,712-byte [control message record](#function-libp2p_gs_send_ids). Its field list starts at dispatch offset 96. The outer key is 42 with length equal to the ID length plus two and no source bytes. The next key is 10 with the ID length and its nonzero state offset. A zero key terminates the list.

### Returns

- Status zero covers a skip, allocation failure, queue rejection and successful publication.

### Caller must

- Provide exclusive, separate state and dispatch storage with at least eight-byte alignment. Keep the live ID of 1 to 32 bytes outside allocator destinations.
- Validate the pending message, sender and topic. Supply the peer table start, count and 184-byte stride in the state layout. The subscription matrix has a 64-byte entry per topic and a row per peer.
- Prepare the dispatch header and descriptors from that message. Maintain the [callee conditions](../models/gs-send-ids.md) for each eligible peer after earlier sends.

### Function does

- Skip a disabled threshold or a data length below the threshold.
- Visit peers in increasing index order. Exclude the sender. Require a ready GossipSub stream, IDONTWANT support, subscription and mesh membership.
- Exclude peers negotiating partial delivery for this topic when the node requests it. Store the selected peer offset at dispatch offset 88 and invoke the control sender once for each remaining peer.

### Function never

- Retains the request, changes its header, calls the OS or retries an unsuccessful offer.

### Effects

The [control sender](#function-libp2p_gs_send_ids) updates the record, allocator and queues. The caller can reuse the record on return. With no selected peer, both state buffers remain unchanged.

### Limits

At most 65,535 peers and 65,535 topics. The function uses 80 bytes of local stack including the x86-64 return address. The [model](../models/gs-idontwant.md) includes the nested stack and instruction bounds.

### ABI

- Role: L0.
- Symbol: `libp2p_gs_idontwant`, local to its object.
- Convention: the section 6 core ABI with pointers to state and request in that order and a u64 status.

### Reference

See the [fanout reference](../../lean/Reference/GSIDontWant.lean) and [selection equivalence](../../lean/Proofs/GSIDontWantWords.lean).

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/gs-idontwant.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GSIDontWant.ARM64.equal`](../../lean/Proofs/GSIDontWantARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSIDontWantARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.GSIDontWant.X86_64.equal`](../../lean/Proofs/GSIDontWantX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSIDontWantX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.GSIDontWant.RISCV64.equal`](../../lean/Proofs/GSIDontWantRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSIDontWantRISCV64Equal.lean) | Linux |

## Function `libp2p_gs_announce`

Sends our subscription change to every gossipsub peer.

### Signature

```
libp2p_gs_announce(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | in/out | Mutable instance buffer |
| `request` | input | Separate aligned buffer containing six little-endian u64 words |

The request contains the peer table byte offset, peer count, topic byte offset, subscription bit, wants bit and sends bit in that order. Both offsets are relative to the state. The final two bits are topic flags 2 and 3 respectively, each masked by the subscription bit. All three bits are zero or one.

### Caller must

- Supply a valid peer table, a readable request and consistent topic flags. Give the function exclusive access to state and ensure each ready peer can enter the subscription sender.

### Function does

- Checks each 184-byte peer slot in table order with `libp2p_gs_ready`.
- Calls `libp2p_gs_send_sub` once per ready peer using private storage. The sender handles allocation and queue rejection. Iteration continues after rejection.
- Returns status zero when the scan finishes, including an empty scan.

### Function never

- Changes the request or makes an OS call.

### Limits

- The peer count is at most 65,535. The peer table and topic fit within the state buffer.
- Uses 128 bytes of stack on each ISA, including the x86-64 return address and excluding nested calls.

### ABI

- Role: L0.
- This local function takes the state pointer first and the request pointer second in the core calling convention of section 6. It returns a u64 status. The [model](../models/gs-announce.md) describes the callee boundaries and memory requirements.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/gs-announce.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GSAnnounce.ARM64.equal`](../../lean/Proofs/GSAnnounceARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSAnnounceARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.GSAnnounce.X86_64.equal`](../../lean/Proofs/GSAnnounceX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSAnnounceX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.GSAnnounce.RISCV64.equal`](../../lean/Proofs/GSAnnounceRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GSAnnounceRISCV64Equal.lean) | Linux |

## Function `libp2p_gossip_peer_up`

Initializes the peer’s IDONTWANT ring and attempts to open its outbound GossipSub stream.

### Signature

```
libp2p_gossip_peer_up(state, peerIndex) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Pointer to the node state |
| `peerIndex` | input | Pointer to the u64 index of the [peer](connections.md#type-peer) |

### Returns

- Status zero covers both successful opening and resource exhaustion.

### Caller must

- Supply exclusive access to the aligned state and a separate aligned index word. The peer must exist and name a live primary connection.
- Provide valid peer, connection, stream, heap and IDONTWANT layouts with disjoint tables. Meet the [stream opening conditions](streams.md#function-libp2p_stream_open) for an outbound GossipSub stream.

### Function does

- Clears the peer’s IDONTWANT head, heartbeat count and every byte of its ring, including the case of zero configured slots.
- Attempts to open a GossipSub stream on the primary connection with one proposal plus one for each enabled version among 1.2 and 1.3. On success, stores its stream index in `P_GS_OUT`.

### Function never

- Changes the peer index argument, overwrites `P_GS_OUT` on exhaustion or makes an OS call.

### Effects

- The ring reset and any stream ID reservation survive exhaustion. The [stream opening rules](streams.md#function-libp2p_stream_open) govern queue ownership and cleanup.

### Limits

- The local frame uses 112 bytes on ARM64 and RISC-V and 144 bytes on x86-64 including the return address.

### ABI

- Role: L0.
- Symbol: `libp2p_gossip_peer_up`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `peerIndex`.

### Reference

- The [Lean reference](../../lean/Reference/GossipPeerUp.lean) composes ring reset, stream creation and index publication. The [model](../models/gossip-peer-up.md) lists assumptions and limits.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/gossip-peer-up.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GossipPeerUp.ARM64.equal`](../../lean/Proofs/GossipPeerUpARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GossipPeerUpARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.GossipPeerUp.X86_64.equal`](../../lean/Proofs/GossipPeerUpX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GossipPeerUpX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.GossipPeerUp.RISCV64.equal`](../../lean/Proofs/GossipPeerUpRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GossipPeerUpRISCV64Equal.lean) | Linux |

## Function `libp2p_gossip_peer_down`

Removes a disconnected peer from every topic.

### Signature

```
libp2p_gossip_peer_down(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Core state containing the promise table, peer-topic cells and topics |
| `request` | input | Five consecutive little-endian u64 words giving the peer index, time in milliseconds, topic count, first cell offset and first topic offset |

### Returns

- Returns zero after processing all topics.

### Caller must

- Give the function exclusive access to state and keep the request stable. Both buffers must be aligned to eight bytes and disjoint.
- Select the peer's row of 64-byte cells and the array of 456-byte topics using offsets from the state base. Validate the full extents, the promise table and the counts before calling.
- Supply consistent membership and counter fields and the time and scoring inputs required by [mesh removal](#function-libp2p_mesh_remove).

### Function does

- Clears promises for this peer and skips unused topics.
- Charges eligible mesh departures before removing the peer. Decrements the subscriber and fanout counts according to the old flags and clears the peer's membership word.
- Releases a topic when its retaining flags and all three counts are zero.

### Function never

- Makes an OS call or allocates memory.

### Effects

- Preserves backoffs and retained scores except for the applicable mesh failure penalty. The scoring operation can set floating-point exception flags.

### Limits

- Including nested frames, reserves 96 bytes on ARM64 and x86-64, and 144 bytes on RISC-V. On x86-64 the caller also supplies the eight-byte return address.
- With n topics, executes at most 8,224 instructions plus 75n on ARM64, 85n on x86-64 or 1,046n on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_gossip_peer_down`, local to its object.
- Convention: the section 6 core ABI for each ISA.
- Argument order: `state`, `request`.

### Reference

- The [Lean reference](../../lean/Reference/GossipPeerDown.lean) combines promise removal with the topic traversal.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/gossip-peer-down.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GossipPeerDown.ARM64.equal`](../../lean/Proofs/GossipPeerDownARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GossipPeerDownARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.GossipPeerDown.X86_64.equal`](../../lean/Proofs/GossipPeerDownX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GossipPeerDownX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.GossipPeerDown.RISCV64.equal`](../../lean/Proofs/GossipPeerDownRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GossipPeerDownRISCV64Equal.lean) | Linux |

## Function `libp2p_gossip_out_ready`

Marks a peer ready and sends it our subscriptions.

### Signature

```
libp2p_gossip_out_ready(state, request) → status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | in/out | Node state buffer |
| `request` | input | Five aligned 64-bit words in native byte order |

The request holds the topic table offset, slot count, peer offset, readiness mask and extension advertisement flag. Both offsets are relative to the state buffer. The caller supplies mask 14 for meshsub 1.2 and 1.3, or 6 for an older protocol. Only meshsub 1.3 sets the advertisement flag to 1. The request and state are disjoint.

### Caller must

- Supply a valid peer and topic table, the outbound stream and a readable request. Give the function exclusive access to state and meet the extension and subscription senders’ memory requirements.

### Function does

- Sets the requested peer flags by bitwise OR.
- Calls `libp2p_gs_send_ext` first when the advertisement flag is set.
- Visits slots in order and calls `libp2p_gs_send_sub` for each occupied topic with its subscription bit set. The two partial message flags come from bits 2 and 3.
- Continues after allocation failure or queue rejection and returns status zero.

### Function never

- Makes an OS call or modifies the input request.

### Limits

- Visits at most 4,096 slots of 456 bytes each.
- Uses 128 bytes of stack on each ISA, including the return address and excluding nested calls.

### ABI

- Role: L0.
- The local symbol `libp2p_gossip_out_ready` takes `state` and `request` in that order under the core ABI in ARCHITECTURE.md section 6.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/gossip-out-ready.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.GossipOutReady.ARM64.equal`](../../lean/Proofs/GossipOutReadyARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GossipOutReadyARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.GossipOutReady.X86_64.equal`](../../lean/Proofs/GossipOutReadyX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GossipOutReadyX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.GossipOutReady.RISCV64.equal`](../../lean/Proofs/GossipOutReadyRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/GossipOutReadyRISCV64Equal.lean) | Linux |

## Function `libp2p_gossip_in_ready`

Records the inbound GossipSub stream for its peer and resets extension negotiation.

### Signature

```
libp2p_gossip_in_ready(state, query) → status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | [State](node.md#type-state) |
| `query` | input | 8-byte aligned word holding the state-relative byte offset of the stream record |

### Caller must

- Supply an aligned and well-formed state with disjoint stream and peer tables.
- Supply the offset of an existing stream with a valid peer index and make the query readable separately from state and stack storage.
- Serialize writes to the two selected peer fields during the invocation.

### Function does

- Uses StreamIndex and PeerAt to locate the stream index and peer record.
- Sets `P_GS_IN` to the stream index and clears `PF_EXT_SEEN`, `PF_EXT_GOT`, and `PF_PARTIAL`.
- Preserves all other state bytes and the query, then returns status zero.

### Function never

- Makes an OS call, retains a pointer, or publishes an action.

### Ownership and disclosure

The caller establishes the table extents, the alignment and separation of the
buffers, and exclusive access to the state. It keeps the query stable until
return. The runtime supplies the mapped instructions, a private stack and
ordinary memory with the declared permissions. Concurrent writes may only
touch disjoint memory. The caller retains both buffers on return.

Code, stack and buffer addresses, the stream offset and the selected peer
offset are public. Other record contents are private. Only the inbound index
and the masked flags change in state. The caller protects temporary stack
storage and registers and controls when to invoke the function and how to
use the updated state.

### Proof claims

The `equal` claim includes both lookups, the ordered peer updates, the
zero status and preservation of the query and all other state bytes.

- [Libp2p.GossipInReady.X86_64.equal](../../lean/Requirements/GossipInReadyX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.GossipInReady.ARM64.equal](../../lean/Requirements/GossipInReadyARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.GossipInReady.RISCV64.equal](../../lean/Requirements/GossipInReadyRISCV64Equal.lean) covers Linux.

### Limits

- Private stack frame: 64 bytes on ARM64, 48 bytes on RISC-V, and 40 bytes on x86-64. Each x86-64 nested call uses one further eight-byte return slot.

### ABI

- Role: L0.
- Symbol: `libp2p_gossip_in_ready`, local to its object.
- Convention: section 6 of ARCHITECTURE.md.
- Argument order: `state`, `query`.

### Reference

The [Lean reference](../../lean/Reference/GossipInReady.lean) uses the
[pinned stream and peer layout](https://github.com/bitminetech/asm-libp2p/blob/1ef7f713bc8833ddf25ff82d274680d2537728fb/include/state.inc)
and the [GossipSub specification](https://github.com/libp2p/specs/tree/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub).

### Test vectors

- The [candidate reference cases](../../verification/candidates/ReferenceVectors.lean) and [assembly vectors](../../verification/candidates/vectors.c) exercise 6,482 combinations of membership, readiness, score, stride and deadline, including empty and singleton tables.
- The [score reference cases](../../verification/sort-score/ReferenceVectors.lean) and [assembly vectors](../../verification/sort-score/vectors.c) check 5,837 lists against floating-point comparisons. Cases include repeated indexes, ties, subnormals, infinities and NaNs.
- The [seen eviction reference cases](../../verification/seen-drop-tail/ReferenceVectors.lean) and [direct vectors](../../verification/seen-drop-tail/vectors.c) check empty, partial and full rings, wraparound, collisions, reinsertion, guard bytes and unchanged inputs.
- The [index deletion reference cases](../../verification/idx-del/ReferenceVectors.lean) and [direct vectors](../../verification/idx-del/vectors.c) compare gap repair with reinsertion. They cover collisions, wraparound, absent entries, non-power-of-two capacities and lengths from 0 through 32.
- [Lean reference vectors](../../verification/gossip-in-ready/ReferenceVectors.lean) cover 7,560 combinations of stream index, peer index, table placement, flags and prior contents.
- [Direct assembly vectors](../../verification/gossip-in-ready/vectors.c) check the state, query and status against the expected updates.

## Function `libp2p_gossip_rx`

Reads RPCs from a peer's gossipsub stream.

### Signature

```
libp2p_gossip_rx(stream, p, n)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | state | [`Stream`](streams.md#type-stream) slot |
| `p` | input | n bytes |
| `n` | input | u64 |

### Function does

- Reads the varint length of each RPC, then that many bytes into one heap block, and handles a whole RPC with `libp2p_rpc_handle`.
- Skips an empty RPC, and an RPC the heap cannot hold.
- Keeps the block of an RPC that PARTIAL actions refer to on the kept list, linked by `HB_NEXT`, until the next step; frees the others.
- Resets the stream with PROTOCOL for an RPC above `max_rpc`, or a length prefix of more than 6 bytes.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 256 bytes on x86-64 (return address included), 256 bytes on ARM64, 272 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_gossip_rx`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `stream`, `p`, `n`.

## Function `libp2p_rpc_handle`

Handles one whole RPC of a peer.

### Signature

```
libp2p_rpc_handle(peer, p, n) -> 1 or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `peer` | input | u64: a peer slot index |
| `p` | input | n bytes |
| `n` | input | u64 |

### Function does

- Ignores the RPC of a peer that is not connected, or whose score is below `graylist_threshold`.
- Handles subscriptions (field 1), publish (field 2), control (field 3) and partial (field 10) in their order.
- Stops at a field that is not well formed.
- Then marks the peer PF_EXT_SEEN: its extensions are known.
- Gives 1 when a PARTIAL action refers to bytes of the RPC, else 0.

### Function never

- Makes an OS call.

### Limits

- Own stack use is 176 bytes on x86-64 including the return address, 176 bytes on ARM64 and 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_rpc_handle`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V). It returns 1 or 0, not a status.
- Argument order: `peer`, `p`, `n`.

## Function `libp2p_field_bytes`

Finds the first length-delimited field with the requested number.

### Signature

```
libp2p_field_bytes(source, transfer) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `source` | input | Aligned bytes with an independently established extent of at least `offset + count` bytes |
| `transfer` | state | Three consecutive little-endian u64 words, 24 bytes |

The transfer words initially contain the byte offset, available byte count and requested field number. The offset ranges from zero to seven.

### Returns

- Status zero on every valid call, including malformed input.

### Caller must

- Supply both arguments at eight-byte aligned addresses with accessible extents that fit without wrapping. Establish the slice bounds independently of its contents.
- Give the reader exclusive read and write access to the transfer record. Keep it disjoint from the input, code, constants, stack and return address.
- Meet the core ABI and supply a valid executable return address outside the function. On x86-64 the return slot must be readable.
- Treat the addresses, count, offset, requested number and input bytes as public for the execution trace.

### Function does

- Reads fields in order using the [field reader rules](peer-ids.md#function-libp2p_pb_next). Skips scalars and length-delimited fields with other numbers.
- On the first match, writes the byte position of its payload relative to `source + offset` and its length. Even a zero-length match has a positive position.
- On exhaustion or a malformed field before a match, writes zero for both results. Ignores all bytes after a match.

### Function never

- Changes the source, reads outside the slice, retains a pointer or makes an OS call.

### Effects

- Replaces only the first two transfer words and preserves the requested field number.

### Limits

- Uses eight stack bytes on x86-64 for the return address and none on ARM64 or RISC-V.
- Retires at most `16 + 580 * (count + 1)` instructions. Every skipped field advances the cursor.

### ABI

- Role: L0.
- Symbol: `libp2p_field_bytes`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `source`, `transfer`.

### Reference

- The [field search](../../lean/Reference/FieldBytes.lean) uses the [EthLib varint adapter](../../lean/Reference/VarintGet.lean) and EthLib byte readers. See the [model and checks](../models/field-bytes.md).

### Proofs

- [`Libp2p.FieldBytes.ARM64.equal`](../../lean/Requirements/FieldBytesARM64Equal.lean) covers all nine claims for ARM64.
- [`Libp2p.FieldBytes.X86_64.equal`](../../lean/Requirements/FieldBytesX86_64Equal.lean) covers all nine claims for x86-64.
- [`Libp2p.FieldBytes.RISCV64.equal`](../../lean/Requirements/FieldBytesRISCV64Equal.lean) covers all nine claims for RISC-V.

## Function `libp2p_peer_topic`

Gives PEER_TOPIC for a subscription change of a peer.

### Signature

```
libp2p_peer_topic(actions, topic, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `actions` | state | Initialized action list with an exclusive writable append area |
| `topic` | input | A 456-byte [Topic](#type-topic) slot |
| `request` | input | Two little-endian u64 words holding the [peer handle](node.md#type-handle) and subscription bit |

### Returns

- Zero after appending one [PeerTopicAction](#type-peertopicaction).
- One if there is too little room. All buffers remain unchanged.

### Caller must

- Supply disjoint eight-byte-aligned buffers for one subscription change. Pack the current generation in the high 32 bits of the handle and the slot index in the low 32 bits. A flag of one means joined and zero means left.
- The list header holds its extent, data offset and occupied byte count. The offset is at least 24. The offset and count are multiples of eight and their sum fits in the extent.
- Store the topic name at byte 32 with its length of at most 256 at byte 16. Own the list until publication and serialize access.
- Treat all arguments and the notification as public. Keep confidential data out of call selection, allocation and publication timing.

### Function does

- Check capacity before writing. On success, append the peer handle, subscription bit and exact name. Zero the padding through the next multiple of eight bytes and update the occupied count.

### Function never

- Modify memory outside the list count and appended record, make OS calls or retain pointers.

### Limits

- The leaf executes at most 40 plus seven instructions per name byte. Its only stack use is the eight-byte return address on x86-64.

### ABI

- Role: L0.
- The local symbol `libp2p_peer_topic` takes three buffer pointers in signature order under the core ABI.
- The `libp2p_rpc_sub` caller prepares the peer handle and flag. It checks the notification status before changing the subscription.

### Reference and proofs

- `equal` covers both statuses, the exact list update, memory permissions and ownership, ABI, termination, public trace and effects.

The [reference](../../lean/Reference/PeerTopic.lean) uses the shared handle encoding and action reservation semantics. The [model notes](../models/peer-topic.md) describe the proof boundary, source pins and linked-image checks. The [reference cases](../../verification/peer-topic/ReferenceVectors.lean) and [direct vectors](../../verification/peer-topic/vectors.c) cover every valid name length and both flags.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.PeerTopic.ARM64.equal`](../../lean/Proofs/PeerTopicARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerTopicARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerTopic.X86_64.equal`](../../lean/Proofs/PeerTopicX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerTopicX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerTopic.RISCV64.equal`](../../lean/Proofs/PeerTopicRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerTopicRISCV64Equal.lean) | Linux |

## Function `libp2p_rpc_sub`

Handles one subscription option received from a peer.

### Signature

```
libp2p_rpc_sub(state, request, actions, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Node state containing the packet and topic, peer and subscription tables |
| `request` | input | Three little-endian u64 words giving peer slot, packet offset in state and byte length |
| `actions` | state | Action buffer with capacity, start offset and occupied byte count |
| `now` | input | Current time as one little-endian u64 |

### Return value

Zero means success, including ignored options. One means the PEER_TOPIC notification would exceed capacity. Both writable buffers remain unchanged on that failure.

### Caller must

- Supply disjoint, eight-byte-aligned buffers with valid extents, consistent tables and a readable packet. Keep inputs stable and own writable storage and the private stack exclusively.
- Provide a valid peer slot, at most 4,096 topic rows and a positive mesh count for each mesh membership. Unused rows must have no active subscription for this peer.
- Meet the entry requirements of each reached field reader, hash, lookup, notification and mesh removal call.

### Function does

- Reads subscribe (field 1), topicid (field 2), requestsPartial (field 3) and supportsSendingPartial (field 4). A request implies support. Ignores malformed options and names outside 1 to 256 bytes.
- Refreshes partial flags on a repeated subscription. On a new subscription, takes a free topic slot if necessary, increments the subscriber count and emits PEER_TOPIC.
- On departure, emits PEER_TOPIC, removes any mesh and fanout membership, clears subscription and partial flags, decrements the subscriber count and releases an unused topic.
- Ignores redundant departures and subscriptions needing an unavailable slot.

### Function never

- Makes an OS call or retains pointers into the request.

### Limits

- Uses 656 bytes on x86-64 including the return address and 640 bytes on ARM64 and RISC-V. The caller provides another 4,096 bytes for nested calls.

### ABI

- Role: L0.
- Symbol: `libp2p_rpc_sub`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `actions`, `now`.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/rpc-sub.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.RpcSub.ARM64.equal`](../../lean/Proofs/RpcSubARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RpcSubARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.RpcSub.X86_64.equal`](../../lean/Proofs/RpcSubX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RpcSubX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.RpcSub.RISCV64.equal`](../../lean/Proofs/RpcSubRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RpcSubRISCV64Equal.lean) | Linux |

## Function `libp2p_rpc_msg`

Handles one published message received from a peer.

### Signature

```
libp2p_rpc_msg(state, request, actions, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Node state containing the packet, peer and topic tables, subscription grid, pending slots and heap |
| `request` | input | Three little-endian u64 words giving peer slot, packet offset in state and byte length |
| `actions` | state | Action buffer with capacity, start offset and occupied byte count |
| `now` | input | Current time as one little-endian u64 |

### Return value

Zero means the message was handled or ignored. One means the MESSAGE action would exceed capacity. In that case both writable buffers are unchanged.

### Caller must

- Supply separate, eight-byte-aligned buffers with valid extents, a readable packet and a valid peer slot. Own the state, actions and private stack exclusively. Keep both input buffers stable.
- Provide consistent peer and topic tables, a subscription grid, a pending table with at most 1,048,576 slots, and a valid allocator. The packet must lie outside the header and blocks available to the allocator.
- Limit the topic table to 4,096 rows and meet the entry requirements for every reached callee.

### Function does

- Reads data (field 2) and topic (field 4). The last length-delimited occurrence of each wins. Ignores malformed packets, names outside 1 to 256 bytes and topics without an active subscription.
- Applies StrictNoSign. Fields 1, 3, 5 and 6 or data above `max_data` trigger invalid-message scoring for the peer and topic when scoring is enabled and configured.
- Selects a free pending slot, checks action capacity, allocates a block, copies the data and appends MESSAGE with the pending and peer handles, the data location and the topic.
- Ignores messages when no pending slot or heap block is available.

### Function never

- Makes an OS call or retains pointers into the request.

### Limits

- Uses 656 bytes on x86-64 including the return address and 640 bytes on ARM64 and RISC-V. The caller provides another 4,096 bytes for nested calls.

### ABI

- Role: L0.
- Symbol: `libp2p_rpc_msg`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `actions`, `now`.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/rpc-msg.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.RpcMsg.ARM64.equal`](../../lean/Proofs/RpcMsgARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RpcMsgARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.RpcMsg.X86_64.equal`](../../lean/Proofs/RpcMsgX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RpcMsgX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.RpcMsg.RISCV64.equal`](../../lean/Proofs/RpcMsgRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RpcMsgRISCV64Equal.lean) | Linux |

## Function `libp2p_rpc_control`

Handles one ControlMessage of a peer.

### Signature

```
libp2p_rpc_control(peer, p, n)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `peer` | input | u64: a peer slot index |
| `p` | input | n bytes |
| `n` | input | u64 |

### Function does

- Handles ihave (1), iwant (2), graft (3), prune (4), idontwant (5) and extensions (6) in their order; stops at a field that is not well formed.

### Function never

- Makes an OS call.

### Limits

- Own stack use is 160 bytes on x86-64 including the return address, 160 bytes on ARM64 and 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_rpc_control`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `peer`, `p`, `n`.

## Function `libp2p_ctl_extensions`

Handles a peer’s ControlExtensions message.

### Signature

```
libp2p_ctl_extensions(source, transfer) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `source` | input | Aligned bytes with an independently established extent of at least `offset + count` bytes |
| `transfer` | state | Five consecutive little-endian words, 40 bytes |

The transfer record holds the starting byte offset (zero through seven), available byte count, peer flags, an increment of one, and the binary64 P7 counter. The first four words are u64. The caller takes the flags and counter from the peer slot and copies the results back.

### Returns

- Status zero on every valid call, including malformed input.

### Caller must

- Supply both arguments at eight-byte aligned addresses with accessible extents that fit without wrapping. Establish the slice bounds independently of its contents.
- Give the reader exclusive read and write access to the transfer record. Keep it disjoint from the input, code, constants, stack and return address.
- Meet the core ABI and supply a valid executable return address outside the function. On x86-64 the return slot must be readable.
- Treat the addresses, count, offset, flags, counter and input bytes as public for the execution trace.
- Supply the [behaviour penalty](scoring.md#function-libp2p_behaviour_penalty) floating-point environment, including nearest-even rounding, gradual underflow and masked exceptions.

### Function does

- If either `PF_EXT_SEEN` or `PF_EXT_GOT` is set, add one to P7 using the behaviour penalty rules. Keep the flags unchanged.
- Otherwise set `PF_EXT_GOT`. Read complete fields in order using the [protobuf field rules](peer-ids.md#function-libp2p_pb_next). Stop at the first malformed field or the end of the slice. The last complete varint for field ten determines the value of `partialMessages`. An absent value means false.
- Set `PF_PARTIAL` when that value is nonzero. Preserve all previously set flags and the P7 counter on this first-message path.

### Function never

- Changes the source, reads outside its declared slice, retains a pointer or makes an OS call.

### Effects

- Writes only the flags word or the counter word. The counter update can accrue floating-point exception flags.

### Limits

- Uses eight stack bytes on x86-64 for the return address and none on ARM64 or RISC-V.
- Retires at most `641 + 580 * (count + 1)` instructions.

### ABI

- Role: L0.
- Symbol: `libp2p_ctl_extensions`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `source`, `transfer`.

### Reference

- The [extension handler](../../lean/Reference/CtlExtensions.lean) uses the EthLib-backed field reader and the binary64 penalty reference. See the [model and checks](../models/ctl-extensions.md).

### Proofs

- [`Libp2p.CtlExtensions.ARM64.equal`](../../lean/Requirements/CtlExtensionsARM64Equal.lean) covers all nine claims for ARM64.
- [`Libp2p.CtlExtensions.X86_64.equal`](../../lean/Requirements/CtlExtensionsX86_64Equal.lean) covers all nine claims for x86-64.
- [`Libp2p.CtlExtensions.RISCV64.equal`](../../lean/Requirements/CtlExtensionsRISCV64Equal.lean) covers all nine claims for RISC-V.

## Function `libp2p_rpc_partial`

Handles one PartialMessagesExtension received from a peer.

### Signature

```
libp2p_rpc_partial(state, request, actions, retained) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Node state including the received RPC and tables |
| `request` | input | Three little-endian u64 words giving peer slot, extension offset in state and byte length |
| `actions` | state | Writable action list with initialized header |
| `retained` | output | One little-endian u64 |

### Return value

Returns zero on success. A value of one means the action would exceed capacity. That case leaves both writable buffers unchanged.

### Caller must

- Supply four disjoint, eight-byte-aligned buffers whose extents fit in the address space. Keep inputs stable and give the function exclusive access to writable buffers and its private stack.
- Provide an initialized peer slot and consistent topic, subscription and action tables. The packet span must be readable in state. Meet the entry conditions of each reached field reader, digest, topic lookup and action reservation.
- Keep referenced packet bytes alive when the function reports retention. Read the retention flag only after success.

### Function does

- Checks the node setting and the peer's negotiated partial-message capability.
- Reads the last length-delimited occurrence of each of the four fields. Requires a topic of 1 to 256 bytes and a group field. An empty group is valid.
- Keeps message bytes only for a matching topic that accepts partial messages. Metadata may be delivered independently.
- Appends a PARTIAL action if message or metadata bytes remain. The action includes a copy of the topic and offsets into state for the group and any nonempty payloads.
- Writes one to `retained` on delivery and zero when the extension is ignored, including malformed input.

### Function never

- Makes an OS call or changes the packet or subscription tables.

### Limits

- Uses 512 bytes of stack on x86-64 including the return address and 496 bytes on ARM64 and RISC-V. The caller provides another 4,096 bytes for nested calls.

### ABI

- Role: L0.
- Symbol: `libp2p_rpc_partial`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `actions`, `retained`.

### Reference

- The [Lean reference](../../lean/Reference/RpcPartial.lean) composes the EthLib-backed protobuf reader, topic lookup and action reservation.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/rpc-partial.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.RpcPartial.ARM64.equal`](../../lean/Proofs/RpcPartialARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RpcPartialARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.RpcPartial.X86_64.equal`](../../lean/Proofs/RpcPartialX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RpcPartialX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.RpcPartial.RISCV64.equal`](../../lean/Proofs/RpcPartialRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/RpcPartialRISCV64Equal.lean) | Linux |

## Function `libp2p_backoff_secs`

Rounds a public PRUNE backoff duration up from milliseconds to whole seconds. See the [verified model](../models/backoff-secs.md).

### Signature

```
libp2p_backoff_secs(ms, seconds) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ms` | input | Little-endian u64 |
| `seconds` | output | Little-endian u64 |

### Caller must

- Supply two disjoint, accessible, 8-byte-aligned words. The output word must be writable and disjoint from code and the callee’s stack.

### Function does

- Writes the smallest number of whole seconds that covers the input duration, including zero. All u64 inputs are accepted.
- Returns status 0.

### Function never

- Makes an OS call.
- Reads the initial output bytes.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- The same instruction and data-address sequence runs for every input at a fixed placement. The duration and returned seconds are public.

### ABI

- Role: L0.
- Symbol: `libp2p_backoff_secs`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with one pointer per word and an integer status.
- Argument order: `ms`, `seconds`.

## Function `libp2p_prune_to`

Extends a peer's topic backoff and attempts to queue a PRUNE message.

### Signature

```
libp2p_prune_to(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | in/out | Mutable state buffer containing peer, topic, membership, heap and queue data |
| `request` | input | Four consecutive little-endian u64 words holding peer and topic indices, current time and backoff duration in milliseconds |

### Function does

- Stores the later of the existing deadline and the sum of current time and duration.
- Rounds the duration up to whole seconds for the PRUNE message. The deadline stands even if allocation or queueing fails.
- Returns status zero after the attempt. The sender handles queue rejection and frees an unused allocation.

### Function never

- Makes an OS call or changes the request.

### Limits

The indices refer to valid slots and the sum of current time and duration fits in a u64.
Allow 176 bytes below the incoming stack pointer including nested calls, plus the incoming return address on x86-64.

### ABI

- Role: L0.
- Local symbol `libp2p_prune_to` uses the core ABI in ARCHITECTURE.md section 6.
- Pass the state and request pointers in that order. The integer result register holds the status.

### Reference

The [Lean reference](../../lean/Reference/PruneTo.lean) composes the deadline update, seconds conversion and PRUNE sender. The [model notes](../models/prune-to.md) detail the memory and processor assumptions.

### Proofs

The proofs cover the deadline update, both nested calls, ABI preservation, memory safety, termination, concurrency, public trace, disclosure, timing and effects.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.PruneTo.ARM64.equal`](../../lean/Proofs/PruneToARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PruneToARM64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.PruneTo.X86_64.equal`](../../lean/Proofs/PruneToX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PruneToX86_64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.PruneTo.RISCV64.equal`](../../lean/Proofs/PruneToRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PruneToRISCV64Equal.lean) | Linux |

## Function `libp2p_ctl_graft`

Handles a GRAFT of a peer.

### Signature

```
libp2p_ctl_graft(peer, p, n)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `peer` | input | u64: a peer slot index |
| `p` | input | n bytes: ControlGraft |
| `n` | input | u64 |

### Function does

- Ignores a topic we do not subscribe to, or a peer already in the mesh.
- Within a backoff: one behaviour penalty, a second when within `graft_flood_ms` of the PRUNE, then PRUNE.
- A negative score, or a mesh of `d_high` or more and an inbound peer: PRUNE.
- Else the peer joins the mesh with `libp2p_mesh_add`.
- Each PRUNE carries `prune_backoff_ms`.

### Function never

- Makes an OS call.

### Limits

- Own stack use is 464 bytes on x86-64 including the return address, 464 bytes on ARM64 and 480 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_ctl_graft`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `peer`, `p`, `n`.

## Function `libp2p_ctl_prune`

Processes a GossipSub ControlPrune message for one peer.

### Signature

```
libp2p_ctl_prune(input, request, topics, cells) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `input` | input | An aligned buffer containing the message at the requested byte offset |
| `request` | input | Six little-endian u64 words giving byte offset, message length, topic capacity, default backoff in milliseconds, current time in milliseconds and the scoring setting |
| `topics` | state | A contiguous array of 456-byte topic slots |
| `cells` | state | The peer’s row of 64-byte membership cells, one per topic slot |

### Returns

- Returns zero, including when no topic matches.

### Caller must

- Provide four disjoint, eight-byte-aligned buffers and a private stack. Keep the input and request stable and grant exclusive access to the two tables.
- Supply an offset below eight, a length that fits the input after that offset and at most 4,096 topic slots. The buffers must fit without address wraparound.
- Bound each topic name by 256 bytes and maintain consistent membership bits, mesh counts and topic metadata. A joined cell needs a positive mesh count. Supply valid fields and permissions for [mesh removal](#function-libp2p_mesh_remove).

### Function does

- Reads fields with [the protobuf reader](#function-libp2p_pb_next). Uses the last correctly typed topic and backoff before the first malformed field or the end of the message. Ignores exchanged peers.
- Converts backoff seconds to milliseconds after capping the wire value at 86,400 seconds. Uses the configured default when the message supplies no valid backoff.
- Finds the first live topic matching the name byte for byte. Missing names, names longer than 256 bytes and failed searches leave both tables unchanged.
- For a joined peer, scores the departure, clears membership and decrements the mesh count. For any match, stores the greater of the old backoff and the current time plus the delay, with addition modulo 2⁶⁴.

### Function never

- Allocates storage, retains the message or calls the OS.

### Limits

- Including callees, allow 160 stack bytes on ARM64, 176 bytes below the entry stack pointer plus the eight-byte return address on x86-64, and 208 bytes on RISC-V.
- For a message of `n` bytes and `k` topic slots, the execution takes at most `1100 + 612*(n+1) + 2400*k` modeled instructions.

### ABI

- Role: L0.
- Symbol: `libp2p_ctl_prune`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `input`, `request`, `topics`, `cells`.

### Reference

- The [Lean reference](../../lean/Reference/CtlPrune.lean) defines field handling, topic lookup, membership changes and backoff.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/ctl-prune.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.CtlPrune.ARM64.equal`](../../lean/Proofs/CtlPruneARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/CtlPruneARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.CtlPrune.X86_64.equal`](../../lean/Proofs/CtlPruneX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/CtlPruneX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.CtlPrune.RISCV64.equal`](../../lean/Proofs/CtlPruneRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/CtlPruneRISCV64Equal.lean) | Linux |

## Function `libp2p_ctl_ihave`

Handles an IHAVE of a peer.

### Signature

```
libp2p_ctl_ihave(peer, p, n)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `peer` | input | u64: a peer slot index |
| `p` | input | n bytes: ControlIHave |
| `n` | input | u64 |

### Function does

- Heard only from a peer at or above `gossip_threshold`, up to `max_ihave_messages` times and `max_ihave_length` IDs a heartbeat, for a topic we subscribe to.
- Asks for the IDs not seen with one IWANT.
- Records a promise for one of them, at random.

### Function never

- Makes an OS call.

### Limits

- Own stack use is 496 bytes on x86-64 including the return address, 496 bytes on ARM64 and 512 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_ctl_ihave`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `peer`, `p`, `n`.

## Function `libp2p_ctl_iwant`

Handles an IWANT of a peer.

### Signature

```
libp2p_ctl_iwant(peer, p, n)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `peer` | input | u64: a peer slot index |
| `p` | input | n bytes: ControlIWant |
| `n` | input | u64 |

### Function does

- Heard only from a peer at or above `gossip_threshold`.
- Skips IDs longer than 32 bytes. Stages each other ID with its length, hash home and message-cache layout. Converts a nonzero lookup offset into the address of the entry.
- Sends each message still in the cache, while `libp2p_mc_sent` allows it, unless the peer sent IDONTWANT for it.

### Function never

- Makes an OS call.

### Limits

- Own stack use is 240 bytes on x86-64 including the return address, 240 bytes on ARM64 and 256 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_ctl_iwant`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `peer`, `p`, `n`.

## Function `libp2p_ctl_idontwant`

Records message IDs that a peer asked us to withhold.

### Signature

```
libp2p_ctl_idontwant(source, transfer, ring) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `source` | input | Aligned bytes with an independently established extent of at least `offset + count` bytes |
| `transfer` | state | Eight little-endian u64 words, 64 bytes |
| `ring` | state | An array of `slots` records of 48 bytes each |

The transfer words hold the starting offset, input byte count, slot count, message limit, remaining ID budget, heartbeat number, ring head and message count for this heartbeat. Each ring record holds a little-endian u64 heartbeat and u64 ID length followed by 32 bytes of ID storage.

### Returns

- Status zero on every valid call, including malformed messages.

### Caller must

- Supply eight-byte aligned buffers with independently established extents that fit without wrapping. The starting offset is in the range zero through seven. The head must be less than the slot count when the ring is enabled.
- Give the handler exclusive access to the two state buffers. Keep them disjoint from each other, the input, code, constants, stack and return address.
- Follow the core ABI and supply a valid executable return address outside this function. On x86-64 the return slot must be readable.
- Treat the addresses, source bytes and transfer fields as public for the execution trace.

### Function does

- Ignore the message if there are no slots or if the peer has reached the message limit. Otherwise increment the count once, even for an empty input or a zero ID budget.
- Read fields in order under the [protobuf rules](peer-ids.md#function-libp2p_pb_next). Stop on malformed input, end of input or exhaustion of the ID budget. Only length-delimited occurrences of field one consume a budget unit.
- For each such ID with a length from one through 32 bytes, write the heartbeat, length and exact ID bytes at the current head. Advance the head modulo the slot count. Empty and oversized IDs consume budget without advancing the head.

### Function never

- Changes the source, reads beyond the slice, makes an OS call or keeps a pointer after returning.

### Effects

- Updates the message count, remaining budget, head and selected ring entries. Preserves unused ID bytes. The peer lookup uses the stored heartbeat to withhold matching messages for `dontwant_ttl` heartbeats.

### Limits

- Own stack use is eight bytes on x86-64 including the return address and zero bytes on ARM64 and RISC-V.
- Retires at most `20 + 830 * (count + 1)` instructions for a slice of `count` bytes.

### ABI

- Role: L0.
- Symbol: `libp2p_ctl_idontwant`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `source`, `transfer`, `ring`.

### Reference

- The [IDONTWANT reference](../../lean/Reference/CtlIdontwant.lean) uses the EthLib-backed field reader and the pinned ring requirements. See the [model and checks](../models/ctl-idontwant.md).

### Proofs

- [`Libp2p.CtlIdontwant.ARM64.equal`](../../lean/Requirements/CtlIdontwantARM64Equal.lean) covers all nine claims for ARM64.
- [`Libp2p.CtlIdontwant.X86_64.equal`](../../lean/Requirements/CtlIdontwantX86_64Equal.lean) covers all nine claims for x86-64.
- [`Libp2p.CtlIdontwant.RISCV64.equal`](../../lean/Requirements/CtlIdontwantRISCV64Equal.lean) covers all nine claims for RISC-V.

## Function `libp2p_mesh_add`

Adds a peer to the local mesh for a topic and requests a GRAFT.

### Signature

```
libp2p_mesh_add(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Exclusive node state including its heap |
| `request` | input/output | Eight aligned u64 words, 64 bytes in total |

Words 0, 1 and 2 hold the peer index, topic index and current time in milliseconds on entry.
On return the entire record uses the [GRAFT request layout](#function-libp2p_gs_send_graft).
Words 5 and 6 contain the peer and topic offsets.

### Returns

Status 0. Word 1 of the request holds one on queue acceptance and zero otherwise.

### Caller must

- Supply [valid table layouts and indices](../../lean/Requirements/MeshAdd.lean). The peer must be outside this mesh and its topic must have room for one more peer.
- Keep the state and request exclusively owned, aligned and separate from one another, code, private stack and return storage.
- Establish the [GRAFT sender conditions](#function-libp2p_gs_send_graft) with the updated membership, timestamp, count and request offsets.

### Function does

- Sets the membership bit, preserves the other flags, records the graft time and increments the topic mesh count.
- Writes the two slot offsets and passes the state and request to the GRAFT sender. Membership remains effective when allocation fails or the queue rejects the message.

### Function never

- Calls the OS, invokes callbacks or sends bytes directly to the network.
- Changes another peer's membership or another topic's mesh count.

### Limits

The [model](../models/mesh-add.md) bounds execution including the GRAFT sender by 7,035 instructions.
The stack bound including nested calls is 88 bytes on x86-64 including return addresses and 80 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_mesh_add` follows the core ABI in ARCHITECTURE.md section 6.
- Pass the state and request pointers in that order. The integer result register holds the status.

### Reference

- The [Lean reference](../../lean/Reference/MeshAdd.lean) composes the table offsets, membership writes and [GRAFT sender](../models/gs-send-graft.md).

### Proofs

- `equal` covers the state and request updates, the nested GRAFT operation, ABI preservation, memory safety, termination, concurrency, public trace, disclosure, timing and effects.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.MeshAdd.ARM64.equal`](../../lean/Proofs/MeshAddARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MeshAddARM64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.MeshAdd.X86_64.equal`](../../lean/Proofs/MeshAddX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MeshAddX86_64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.MeshAdd.RISCV64.equal`](../../lean/Proofs/MeshAddRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MeshAddRISCV64Equal.lean) | Linux |

## Function `libp2p_mesh_remove`

Charges the departure penalty and removes a peer from a topic mesh.

### Signature

```
libp2p_mesh_remove(cell, topic, now, scoring) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `cell` | state | 64-byte peer-topic record |
| `topic` | state | 456-byte topic record |
| `now` | input | Little-endian u64 time in milliseconds |
| `scoring` | input | Little-endian u64 scoring switch |

### Returns

- Returns zero on every valid call.

### Caller must

- Provide eight-byte aligned pointers with the entire declared lengths available and keep all inputs stable.
- Own the cell exclusively and keep it separate from the other arguments. Supply private stack space disjoint from the records.
- Use round-to-nearest, ties-to-even with gradual underflow and masked floating-point exceptions.
- Pass a current member of this topic with a positive mesh count. Keep the topic record disjoint from all other arguments and exclusively writable.

### Function does

- Tests whether scoring is enabled, the topic is used, bit 1 is set in both the topic and cell flags and the unsigned elapsed time since graft strictly exceeds the activation interval.
- When those tests pass and deliveries are below the threshold, adds the squared delivery deficit to the mesh failure counter at cell offset 40.
- After scoring, clears the membership bit in the cell and decrements the topic mesh count at offset 288.

### Function never

- Makes an OS call or allocates memory.

### Effects

- Preserves unrelated record bytes. Floating-point exceptions accumulate in the target status flags.
- The caller must charge a departure only once.

### Limits

- Makes one call to `libp2p_score_mesh_leave`.
- Uses 32 bytes of stack on all three ISAs. Including the callee and return storage, the bounds are 32 bytes on ARM64, 40 on x86-64 and 80 on RISC-V.
- Executes at most 38 instructions on ARM64, 41 on x86-64 and 1,006 on RISC-V, including nested calls.

### ABI

- Role: L0.
- Symbol: `libp2p_mesh_remove`, local to its object.
- Convention: core ABI.
- Pass pointers in the order `cell`, `topic`, `now`, `scoring`.

### Reference

- The [mesh removal reference](../../lean/Reference/MeshRemove.lean) applies the departure penalty before it changes membership and the mesh count.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/mesh-remove.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.MeshRemove.ARM64.equal`](../../lean/Proofs/MeshRemoveARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MeshRemoveARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.MeshRemove.X86_64.equal`](../../lean/Proofs/MeshRemoveX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MeshRemoveX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.MeshRemove.RISCV64.equal`](../../lean/Proofs/MeshRemoveRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/MeshRemoveRISCV64Equal.lean) | Linux |

## Function `libp2p_candidates`

Lists eligible peers in increasing slot order for one topic.

### Signature

```
libp2p_candidates(peers, column, transfer, list) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `peers` | input | Array of 184-byte peer records |
| `column` | input | First 64-byte entry for the selected topic in the peer-topic table |
| `transfer` | state | Six little-endian u64 words |
| `list` | output | Packed little-endian u32 peer indexes |

### Returns

- Status zero on every valid call. The first transfer word gives the number of matches.

### Caller must

- Supply eight-byte aligned buffers with valid extents and no address wraparound.
- Set the six transfer words to the peer count, row stride in bytes, required flags, rejected flags, binary64 score floor bits and current time.
- Provide one peer record and one accessible topic entry per slot. The row stride is 64 times the number of topics.
- Reserve space for one index per peer. Keep the transfer and list buffers disjoint from each other, the inputs, code and stack.
- Hold the inputs stable and grant exclusive access to the two writable buffers.

### Function does

- Selects peers in state 1 with flag 2 set and an outbound GossipSub stream other than the all-ones sentinel.
- Requires peer flag 1 when the required mask includes `CAND_OUTBOUND` (512).
- Requires subscription and every requested low-byte membership bit. Excludes any rejected low-byte bit.
- When the rejected mask includes `CAND_BACKOFF` (256), excludes peers whose backoff deadline exceeds the current time.
- Excludes a peer when its heartbeat score compares strictly below the floor. An unordered comparison does not exclude a peer.

### Function never

- Calls another function or accesses the operating system.

### Effects

- Writes matching indexes to the list prefix and replaces the first transfer word with the result length.
- Uses public table data, masks, scores, time and addresses for branch and memory access decisions.

### Limits

- The peer and topic counts are each at most 65,536. A selected topic requires at least one topic.
- The instruction bound for `n` peer slots is `10 + 96 * n`.
- The x86-64 return address occupies eight bytes. ARM64 and RISC-V use no stack space.

### ABI

- Role: L0.
- Symbol: `libp2p_candidates`, local to its object.
- Convention: core ABI with four buffer pointers and an integer status.
- Argument order: `peers`, `column`, `transfer`, `list`.

### Reference

- The [Lean filter](../../lean/Reference/Candidates.lean) applies the [pinned selection rules](../models/candidates.md).

### Proofs

- [`Libp2p.Candidates.ARM64.equal`](../../lean/Requirements/CandidatesARM64Equal.lean) covers all nine claims for ARM64.
- [`Libp2p.Candidates.X86_64.equal`](../../lean/Requirements/CandidatesX86_64Equal.lean) covers all nine claims for x86-64.
- [`Libp2p.Candidates.RISCV64.equal`](../../lean/Requirements/CandidatesRISCV64Equal.lean) covers all nine claims for RISC-V.

## Function `libp2p_shuffle`

Reorders a range of candidate peer indices in place using Fisher–Yates.

### Signature

```
libp2p_shuffle(list, range, drbg) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `list` | state | 65,536 little-endian u32 slots |
| `range` | input | Two little-endian u64 words, first index and count |
| `drbg` | state | 32 key bytes followed by a little-endian u64 counter |

### Returns

- Returns zero on completion.

### Caller must

- Pass three disjoint, 8-byte-aligned buffers. Keep the input stable and give the function exclusive access to both state buffers and its private stack.
- Ensure that first plus count is at most 65,536. Pass the aligned list base even when the first index is odd.
- Permit disclosure of the permutation of candidate positions.

### Function does

- Draws an index below the remaining count, exchanges that entry with the last remaining entry, then shortens the range by one. Stops when at most one entry remains.

### Function never

- Changes a list entry outside the range, modifies the generator key or makes an OS call.

### Effects

- Advances the generator counter once per exchange, modulo 2⁶⁴. Empty and singleton ranges consume no draws.

### Limits

- Uses at most 65,535 draws. Including callees, the stack requires 608 bytes on ARM64, 688 bytes on x86-64 including return addresses and 656 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_shuffle`, local to its object.
- Convention: core ABI in section 6 of ARCHITECTURE.md.
- Argument order: `list`, `range`, `drbg`.

### Reference

- [Fisher–Yates with bounded draws](../../lean/Reference/Shuffle.lean) uses [the node generator](node.md#function-libp2p_random_below).

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/shuffle.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.Shuffle.ARM64.equal`](../../lean/Proofs/ShuffleARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ShuffleARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.Shuffle.X86_64.equal`](../../lean/Proofs/ShuffleX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ShuffleX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.Shuffle.RISCV64.equal`](../../lean/Proofs/ShuffleRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ShuffleRISCV64Equal.lean) | Linux |

## Function `libp2p_on_subscribe`

Joins a topic.

### Signature

```
libp2p_on_subscribe(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`SubscribeEvent`](#type-subscribeevent) |

### Function does

- Calls `libp2p_subscribe` with flags `NONE`: the partial flags of the topic stay.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 96 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_on_subscribe`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `event`.

## Function `libp2p_on_partial_subscribe`

Joins a topic with partial flags.

### Signature

```
libp2p_on_partial_subscribe(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`PartialSubscribeEvent`](#type-partialsubscribeevent) |

### Function does

- Calls `libp2p_subscribe` with the flags of the event.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 96 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_on_partial_subscribe`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `event`.

## Function `libp2p_subscribe`

Joins a topic, and sets our partial flags of it.

### Signature

```
libp2p_subscribe(name, n, flags)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `name` | input | n bytes |
| `n` | input | u64 |
| `flags` | input | u64: `LIBP2P_PARTIAL_*`, or `NONE` to keep the flags |

### Function does

- Takes or finds the topic slot; does nothing when the table is full.
- Sets our partial flags of the topic from `flags`; REQUESTS implies SUPPORTS.
- A topic we subscribe to already: tells every peer the new SubOpts when the flags change.
- Else fills the mesh up to `d`: first our fanout peers of the topic, then other subscribed peers at random; each with a score of 0 or more and outside a backoff, each with GRAFT.
- Then clears the fanout, and tells every peer.

### Function never

- Makes an OS call.

### Limits

- Own stack use is 640 bytes on x86-64 including the return address, 704 bytes on ARM64 and 656 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_subscribe`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `name`, `n`, `flags`.

## Function `libp2p_fanout_clear_topic`

Removes every member from one topic's fanout.

### Signature

```
libp2p_fanout_clear_topic(state, topic) -> status
```

### Arguments

| Name | Role | Type |
| --- | --- | --- |
| `state` | State | The complete portable libp2p state buffer |
| `topic` | Input | Two little-endian u64 words, the topic index at byte 0 and its state-relative record offset at byte 8 |

### Returns

- `0` when the fanout is cleared, including an empty fanout.

### Caller must

- Pass disjoint eight-byte-aligned buffers and a valid topic index and matching record offset.
- Provide a state with bounded, disjoint topic and peer-topic tables.
- Set the selected topic's fanout count to the number of its peer-topic entries with `PTF_FANOUT` set.
- Hold exclusive access to the state and input for the duration of the call.

### Function does

- Visit every peer index in increasing order and resolve its selected peer-topic entry with `libp2p_pt`.
- Clear exactly the fanout membership bit in each member's flags and decrement the selected topic count once per member.
- Finish with zero fanout members and a count of zero.
- Preserve all other record fields and the input bytes.

### Function never

- Changes another topic, clears other flag bits, or writes the input buffer.
- Retains a pointer or makes an OS call.

### Effects

The addresses, table geometry, selected topic and membership bits are
public. Callers must choose the operation and its timing from public data.
Other flags and record payloads do not control the instruction or data
access trace. Only the selected membership bits and count may change in
the caller's state. The caller owns the state on return.

### Proof claims

The `equal` claim covers the complete peer loop, each nested lookup,
the final zero count and preservation of all other state and input bytes.

- [Libp2p.FanoutClearTopic.X86_64.equal](../../lean/Requirements/FanoutClearTopicX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.FanoutClearTopic.ARM64.equal](../../lean/Requirements/FanoutClearTopicARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.FanoutClearTopic.RISCV64.equal](../../lean/Requirements/FanoutClearTopicRISCV64Equal.lean) covers Linux.

### Limits

- Visit at most 65,535 peers and invoke one peer-topic lookup per peer.
- Stack of its own is 64 bytes on x86-64 including the incoming return address, 80 bytes on ARM64, and 64 bytes on RISC-V.
- Nested lookup adds an eight-byte return word on x86-64.

### ABI

- Role: L0.
- Symbol: `libp2p_fanout_clear_topic`.
- Convention: common core ABI.
- Argument order: state, topic.

### Reference

- [Fanout clearing and count invariant](../../lean/Reference/FanoutClearTopic.lean)

### Test vectors

- The [candidate reference cases](../../verification/candidates/ReferenceVectors.lean) and [assembly vectors](../../verification/candidates/vectors.c) exercise 6,482 combinations of membership, readiness, score, stride and deadline, including empty and singleton tables.
- The [score reference cases](../../verification/sort-score/ReferenceVectors.lean) and [assembly vectors](../../verification/sort-score/vectors.c) check 5,837 lists against floating-point comparisons. Cases include repeated indexes, ties, subnormals, infinities and NaNs.
- The [seen eviction reference cases](../../verification/seen-drop-tail/ReferenceVectors.lean) and [direct vectors](../../verification/seen-drop-tail/vectors.c) check empty, partial and full rings, wraparound, collisions, reinsertion, guard bytes and unchanged inputs.
- The [index deletion reference cases](../../verification/idx-del/ReferenceVectors.lean) and [direct vectors](../../verification/idx-del/vectors.c) compare gap repair with reinsertion. They cover collisions, wraparound, absent entries, non-power-of-two capacities and lengths from 0 through 32.
- [Lean reference vectors](../../verification/fanout-clear-topic/ReferenceVectors.lean) check the ordered flag and count writes on all 3,602 layouts and membership patterns.
- [Direct fanout vectors](../../verification/fanout-clear-topic/vectors.c) use the pinned internal table fields and compare the complete state against independent membership removal.
- The [GossipSub specification](https://github.com/libp2p/specs/tree/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub) defines the fanout lifecycle. The [repository revision](https://github.com/bitminetech/asm-libp2p/blob/1ef7f713bc8833ddf25ff82d274680d2537728fb/include/state.inc) defines the table layout.

## Function `libp2p_on_unsubscribe`

Leaves a local GossipSub topic.

### Signature

```
libp2p_on_unsubscribe(event, state, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | A validated [`UnsubscribeEvent`](#type-unsubscribeevent) with the topic bytes inline |
| `state` | state | The node buffer containing the peer table, topics, membership matrix, heap and outbound queues |
| `now` | input | One little-endian u64 word holding the current time in milliseconds |

### Returns

- Returns zero, including when the topic is absent or already unsubscribed.

### Caller must

- Supply three disjoint eight-byte-aligned buffers with no address wraparound. Keep the input bytes stable and grant exclusive access to the node and private stack.
- Supply a name of 1 to 256 bytes, at most 4,096 topic slots and at most 65,535 peer slots. Keep topic metadata, peer rows, mesh counts, allocator state and queues consistent. A mesh member requires a positive count.
- Meet the clock, scoring and sender requirements of [PRUNE](#function-libp2p_prune_to), [mesh removal](#function-libp2p_mesh_remove) and [announcements](#function-libp2p_gs_announce). The current time plus the configured backoff must fit in a u64 for each PRUNE.

### Function does

- Finds the first live topic matching the exact length and bytes. Leaves state unchanged on a miss or if we do not subscribe.
- Clears the subscription and both local partial flags. Visits every peer in table order. For each mesh member it extends backoff, attempts PRUNE with `unsub_backoff_ms`, scores the departure and removes the member even when the queue cannot accept a message.
- Announces the unsubscribe to eligible peers. Releases the topic only if flags, peer count, mesh count and fanout count are all zero.

### Function never

- Calls the OS or retains either input pointer.

### Limits

- Allow 4,096 bytes for nested calls below the function’s private frame. The frame takes 128 bytes on ARM64 and RISC-V and 136 bytes on x86-64 plus its eight-byte return address.
- With `k` topic slots and `n` peers, execution takes at most `110 + 2400*k + 15200*n` modeled instructions including callees.

### ABI

- Role: L0.
- Symbol: `libp2p_on_unsubscribe`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `event`, `state`, `now`.

### Reference

- The [Lean reference](../../lean/Reference/OnUnsubscribe.lean) defines search, ordered peer departures, announcement and topic release.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/on-unsubscribe.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.OnUnsubscribe.ARM64.equal`](../../lean/Proofs/OnUnsubscribeARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnUnsubscribeARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnUnsubscribe.X86_64.equal`](../../lean/Proofs/OnUnsubscribeX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnUnsubscribeX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnUnsubscribe.RISCV64.equal`](../../lean/Proofs/OnUnsubscribeRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnUnsubscribeRISCV64Equal.lean) | Linux |

## Function `libp2p_on_publish`

Publishes our own message.

### Signature

```
libp2p_on_publish(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`PublishEvent`](#type-publishevent) |

### Function does

- Does not send a message whose ID is seen.
- Marks the ID seen and valid, and caches the message.
- With `flood_publish`: sends it to every subscribed peer at or above `publish_threshold`.
- Else to the mesh of a topic we subscribe to; or to the fanout (`libp2p_fanout_list`).
- Skips a peer that sent IDONTWANT for the ID, and a peer that gets partial messages of the topic from us (`libp2p_wants_partial`).
- Gives PUBLISHED with the number of peers it went to.

### Function never

- Makes an OS call.

### Limits

- Own stack use is 640 bytes on x86-64 including the return address, 704 bytes on ARM64 and 656 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_on_publish`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `event`.

## Function `libp2p_fanout_list`

Lists the fanout peers of a topic we do not subscribe to.

### Signature

```
libp2p_fanout_list(peers, column, transfer, list, topic, drbg) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `peers` | input | Peer table of `n` slots of 184 bytes |
| `column` | state | The first 64-byte membership cell for this topic, followed by cells at the specified stride |
| `transfer` | state | Six little-endian u64 words giving peer count `n`, stride in bytes, degree, zero, binary64 publish threshold bits and current time in milliseconds |
| `list` | scratch | 65,536 little-endian u32 indices, 262,144 bytes in total |
| `topic` | state | One 456-byte topic slot |
| `drbg` | state | A 32-byte key followed by the eight-byte little-endian generator counter |

### Returns

- Returns zero. The first transfer word gives the number of indices written for publication.

### Caller must

- Provide six mutually disjoint eight-byte-aligned buffers and a private stack. Keep the input stable and grant exclusive access to the other buffers until return.
- Supply at most 65,536 peers. Use a stride of 64 times the topic capacity, from 64 to 4,194,304 bytes. For a nonempty table the column spans at least `(n - 1) * stride + 64` bytes. An empty column needs no accessible bytes.
- Supply consistent membership flags and the fanout count at topic offset 296. Meet the [candidate](#function-libp2p_candidates) and [shuffle](#function-libp2p_shuffle) storage and generator requirements.

### Function does

- Records the current time at topic offset 304. When the fanout is empty, scans for ready subscribers meeting the publish threshold, shuffles their slot indices and sets membership bit 2 for the first `min(degree, eligible count)` entries. Stores that number at topic offset 296.
- Preserves an existing fanout and skips the shuffle in that case. In either case, scans for ready subscribers in the fanout and writes their indices in peer table order.
- Replaces the degree and threshold words with 4 and the binary64 encoding of negative infinity for the final scan. Only the first `n` scratch entries may change.

### Function never

- Allocates storage, calls the OS or retains a borrowed pointer.

### Limits

- Including callees, allow 704 stack bytes on ARM64, 776 bytes below the entry stack pointer plus the eight-byte return address on x86-64, and 752 bytes on RISC-V.
- At most `60 + 11*n` local instructions, two scans bounded by `10 + 96*n` instructions each and one [shuffle](../models/shuffle.md#bounds-and-call-composition) of at most `n` indices.

### ABI

- Role: L0.
- Symbol: `libp2p_fanout_list`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `peers`, `column`, `transfer`, `list`, `topic`, `drbg`.

### Reference

- The [Lean reference](../../lean/Reference/FanoutList.lean) defines the fanout update, final list and generator counter.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/fanout-list.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.FanoutList.ARM64.equal`](../../lean/Proofs/FanoutListARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/FanoutListARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.FanoutList.X86_64.equal`](../../lean/Proofs/FanoutListX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/FanoutListX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.FanoutList.RISCV64.equal`](../../lean/Proofs/FanoutListRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/FanoutListRISCV64Equal.lean) | Linux |

## Function `libp2p_on_message_id`

Takes the ID the application gave a received message.

### Signature

```
libp2p_on_message_id(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`MessageIdEvent`](#type-messageidevent) |

### Function does

- Ends the promises of the ID.
- Seen before: scores the delivery with `libp2p_score_duplicate`, gives MESSAGE_STATUS duplicate, and frees the slot.
- Else marks the ID seen and pending, sends IDONTWANT with `libp2p_gs_idontwant`, and gives MESSAGE_STATUS new: the application judges it with VALIDATION.
- Ignores a stale handle or a message that has its ID already.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_on_message_id`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `event`.

## Function `libp2p_on_validation`

Acts on the verdict of the application.

### Signature

```
libp2p_on_validation(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`ValidationEvent`](#type-validationevent) |

### Function does

- ACCEPT: marks the ID valid, scores the deliveries, caches the message, and sends it to the mesh of the topic but not to the peers that sent it, sent IDONTWANT for it, or get partial messages of the topic from us.
- REJECT: marks the ID invalid and counts an invalid message for each peer that sent it.
- IGNORE: marks the ID ignored.
- Then frees the slot; ignores a stale handle or a message still waiting for its ID.

### Function never

- Makes an OS call.

### Limits

- The private frame uses 256 bytes on x86-64 including the incoming return address, 256 bytes on ARM64 and 272 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_on_validation`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `event`.

## Function `libp2p_seen_delivered`

Tells whether a peer is a deliverer of a seen message.

### Signature

```
libp2p_seen_delivered(query, deliverers, membership) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | 16 bytes containing the u64 peer slot followed by the u64 count |
| `deliverers` | input | 24 bytes reserved for up to 12 little-endian u16 peer slots |
| `membership` | output | u64, 1 when the peer appears in the counted prefix and 0 otherwise |

### Function does

- Gives 1 when the peer is among the deliverers, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_seen_delivered`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 1 or 0, not a status.
- Argument order: `peer`, `seen`.

## Function `libp2p_gossip_timers`

Runs the validation deadlines, retained scores, the heartbeat and score decay.

### Signature

```
libp2p_gossip_timers()
```

### Function does

- Drops a message the application did not judge within `validation_ms`: MESSAGE_STATUS dropped; with no action room, asks for a wakeup now.
- Frees a retained peer past its expiry.
- Runs the heartbeat when due; the next one is `heartbeat_ms` later, or `heartbeat_ms` after now when it fell behind.
- With scoring on, runs score decay when due, the same way.
- Asks for a wakeup at the next of these times.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_gossip_timers`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).

## Function `libp2p_heartbeat`

Runs one gossipsub heartbeat.

### Signature

```
libp2p_heartbeat()
```

### Function does

- Scores every connected peer for this heartbeat.
- Resets the IHAVE and IDONTWANT counters.
- Gives a behaviour penalty for each promise past its deadline.
- Maintains the mesh of each topic we subscribe to, and the fanout of each other topic with one, then gossips with `libp2p_emit_gossip`.
- Moves the message cache to a new window, and drops old seen entries.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_heartbeat`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).

## Function `libp2p_list_score`

Copies the last heartbeat score of the selected peer.

### Signature

```
libp2p_list_score(list, index, state, result) -> status
```

| Name | Role | Type |
|---|---|---|
| `list` | input | Packed little-endian u32 peer slot indices |
| `index` | input | Little-endian u64 |
| `state` | input | Portable node state and peer table |
| `result` | output | Eight score bytes, little-endian |

### Caller must

- Supply aligned, accessible buffers and a result word disjoint from the inputs, code and stack.
- Establish the initialized list count and peer table extent from their actual storage. The index must be below that count and the selected peer slot must be within the state table.
- Keep the lookup's input regions stable during the call. Disjoint peer writes may occur between instructions under the stated memory model.

### Function does

- Reads the selected peer slot and copies its full eight-byte score into `result`.
- Returns status zero.

### Function never

- Changes the input buffers or any other memory.
- Performs floating-point arithmetic or calls another function.

### Limits

- Stack of its own is 8 bytes on x86-64 (the return address) and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_list_score`, local to its object.
- The core ABI passes four pointers in the documented argument order and returns the status in the integer return register.
- Proof `equal` uses the [registered model, reference and expected statements](../models/list-score.md).

## Function `libp2p_list_outbound`

Tells whether the peer at a list place is outbound.

### Signature

```
libp2p_list_outbound(list, i) -> 1 or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `list` | input | u32 peer slot indexes |
| `i` | input | u64 |

### Function does

- Gives 1 when we dialled the peer, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_list_outbound`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V). It returns 1 or 0, not a status.
- Argument order: `list`, `i`.

## Function `libp2p_sort_score`

Sorts a peer list by descending heartbeat score.

### Signature

```
libp2p_sort_score(list, count, peers) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `list` | state | Borrowed region of `SC_LIST` with packed little-endian u32 peer slot indexes |
| `count` | input | One little-endian u64 |
| `peers` | input | Array of 184-byte peer records |

### Returns

- Status zero on every valid call.

### Caller must

- Establish the list and table extents from actual storage without address wraparound.
- Supply eight-byte aligned buffer bases and a writable list region in heartbeat scratch.
- Keep the list separate from the inputs, code and stack.
- Supply initialized entries with indexes below the table capacity.
- Keep the scores and count stable and grant exclusive access to the list.

### Function does

- Reads each selected peer’s binary64 score at byte offset 160.
- Inserts each peer after the nearest preceding peer with a greater or equal score.
- Shifts past unordered comparisons, including comparisons with a NaN.
- Preserves the order of equal scores, including signed zeros.

### Function never

- Changes the count or peer table.
- Calls another function.

### Effects

- Permutes the list in place.
- Treats indexes and scores as public for memory access and branch decisions.

### Limits

- The list and peer table each hold at most 65,536 entries.
- The step bound for `n` list entries is `8 + 32 * n * (n + 3)`.
- Stack use is eight bytes on x86-64 for the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_sort_score`, local to its object.
- Convention: core ABI with three buffer pointers and an integer status.
- Argument order: `list`, `count`, `peers`.

### Reference

- The [Lean sort](../../lean/Reference/SortScore.lean) models the [pinned score ordering and peer layout](../models/sort-score.md).

### Proofs

- [`Libp2p.SortScore.ARM64.equal`](../../lean/Requirements/SortScoreARM64Equal.lean) covers all nine claims for ARM64.
- [`Libp2p.SortScore.X86_64.equal`](../../lean/Requirements/SortScoreX86_64Equal.lean) covers all nine claims for x86-64.
- [`Libp2p.SortScore.RISCV64.equal`](../../lean/Requirements/SortScoreRISCV64Equal.lean) covers all nine claims for RISC-V.

## Function `libp2p_add_from_list`

Adds the first `count` entries of a peer list to a topic mesh in list order.

### Signature

```
libp2p_add_from_list(state, request, list) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | Exclusive node state including its heap |
| `request` | input | Three aligned u64 words holding topic index, count and current time in milliseconds |
| `list` | input | Array of `count` aligned little-endian u32 peer indices |

### Returns

Status 0, including for an empty list.

### Caller must

- Supply up to 65,535 distinct peers. All must be outside the mesh and fit in the remaining capacity.
- Supply separate request and list buffers and protect them, the code and the return address from writes.
- Establish the [mesh insertion preconditions](#function-libp2p_mesh_add) for each successive peer in the state left by earlier insertions.

### Function does

- Reads each index, saves its progress and calls `libp2p_mesh_add` with a private 64-byte request containing the peer, topic and timestamp.
- Continues after a rejected or unallocated GRAFT. Earlier membership changes remain effective.

### Function never

- Writes the request or list, calls the OS or invokes callbacks.

### Limits

The [model](../models/add-from-list.md) bounds the trace by 10 + 7,053 × count instructions, including nested calls.
Allow 192 bytes below the incoming stack pointer and the caller's return address on x86-64.

### ABI

- Role: L0.
- Local symbol `libp2p_add_from_list` uses the core ABI in ARCHITECTURE.md section 6.
- Pass state, request and list pointers in that order. The integer result register holds the status.

### Reference

- The [Lean reference](../../lean/Reference/AddFromList.lean) threads memory through the [mesh insertion model](../models/mesh-add.md).

### Proofs

- The theorems cover ordered insertion, nested calls, ABI preservation, memory safety, termination, concurrency, public trace, disclosure, timing and effects.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.AddFromList.ARM64.equal`](../../lean/Proofs/AddFromListARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/AddFromListARM64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.AddFromList.X86_64.equal`](../../lean/Proofs/AddFromListX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/AddFromListX86_64Equal.lean) | Linux, Windows and macOS |
| [`Libp2p.AddFromList.RISCV64.equal`](../../lean/Proofs/AddFromListRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/AddFromListRISCV64Equal.lean) | Linux |

## Function `libp2p_mesh_maintain`

Maintains our mesh of a topic in the heartbeat.

### Signature

```
libp2p_mesh_maintain(topic)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `topic` | input | u64: a topic slot index |

### Function does

- Takes out mesh peers that are not ready, and those with a negative score with PRUNE.
- Below `d_low`: adds peers at random up to `d`, with a score of 0 or more and outside a backoff.
- Above `d_high`: keeps the `d_score` best by score and others at random up to `d`, with at least `d_out` outbound peers when it can; the rest leave with PRUNE.
- With at least `d_low` peers but fewer than `d_out` outbound ones: adds outbound peers at random, with a score of 0 or more and outside a backoff.
- Every `opportunistic_ticks` heartbeats, when the mesh has more than one peer and its median score is below `opportunistic_threshold`: adds up to `opportunistic_peers` peers at random that score above the median, outside a backoff.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_mesh_maintain`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `topic`.

## Function `libp2p_keep_outbound`

Adjusts the order of the mesh candidates before pruning.

### Signature

```
libp2p_keep_outbound(list, limits, node) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `list` | state | Scratch peer-slot array containing 65,536 little-endian u32 slots |
| `limits` | input | 24 bytes containing u64 fields `kept`, `count`, and `quota` at offsets 0, 8, and 16 |
| `node` | input | Borrowed portable node state with a well-formed peer table |

### Caller must

- Supply 8-byte aligned buffers. Keep the entire list array disjoint from the
  other argument buffers, code, and the frames used by this function and its
  lookups.
- Establish the accessible node-state extent independently of its embedded
  table offsets. The peer table supports at most 65,535 slots. Supply
  `count` at most the peer table count and make each of the first `count`
  array entries name a valid slot.
- Hold the buffers for the duration of the call with exclusive mutation
  access to the list and shared read access to the descriptor and node
  state. Concurrent stores may use disjoint owned memory.
- Treat list order, peer identifiers, their direction bits, table geometry,
  limits and addresses as public. Keep unrelated private node fields out
  of the inputs used for selection. The caller controls when to invoke the
  helper and how to disclose the resulting order.
- On Linux RISC-V, supply disjoint virtual and physical mappings for both
  code ranges, the return site, the three buffers and the private stack.
  Use ordinary RAM and keep translations and permissions stable.

### Function does

- The kept prefix ends at `min kept count`.
- While the outbound count in the prefix is below `quota`, pairs the
  first remaining outbound entry in the suffix with the last remaining
  inbound entry in the prefix, then exchanges those entries. Stops when either
  side runs out of eligible entries or the quota is reached.
- Returns status 0. Writes only the exchanged list slots and private stack.
  Leaves the unused slots, limits, and node state intact.

### Function never

- Never allocates, retains a pointer, performs I/O or changes node metadata.
- Never changes the candidate multiset or exposes unused list capacity.

### Limits

- Reads at most `count + min kept count` list entries for outbound
  classification. Each exchange writes exactly two entries.
- Uses 112 bytes below the entry stack pointer on x86-64, including the
  nested call link. The caller's return address occupies eight more bytes.
  The ARM64 frame uses 112 bytes and the RISC-V frame uses 128 bytes.
  Each frame includes private aligned lookup input and result words.
- With `m = count + min kept count`, the instruction bounds including
  lookups are `64*m + 55` on ARM64, `64*m + 58` on x86-64 and
  `64*m + 71` on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_keep_outbound`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `list`, `limits`, `node`.
- Returns status zero and updates the initialized part of the list in place.

### Reference

The [selection plan](../../lean/Reference/KeepOutbound.lean) and
[model](../models/keep-outbound.md) define the exchange order, reference
sources, public inputs and machine assumptions.

### Proofs

The registered `equal` statements cover list contents, return status, ABI,
memory, termination, disjoint writes, public trace, disclosure, timing and
effects. Each includes the linked outbound lookup.

- [Libp2p.KeepOutbound.ARM64.equal](../../lean/Requirements/KeepOutboundARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.KeepOutbound.X86_64.equal](../../lean/Requirements/KeepOutboundX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.KeepOutbound.RISCV64.equal](../../lean/Requirements/KeepOutboundRISCV64Equal.lean) covers Linux.

## Function `libp2p_fanout_maintain`

Maintains a topic’s fanout during the heartbeat.

### Signature

```
libp2p_fanout_maintain(peers, column, transfer, list, topic, drbg) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `peers` | input | Peer table of `n` slots of 184 bytes |
| `column` | state | The first 64-byte membership cell for this topic, followed by cells at the specified stride |
| `transfer` | state | Eight little-endian u64 words giving peer count `n`, byte stride, 4, zero, binary64 publish threshold bits, current time in milliseconds, target degree and fanout lifetime in milliseconds |
| `list` | scratch | 65,536 little-endian u32 indices, 262,144 bytes in total |
| `topic` | state | One 456-byte topic slot |
| `drbg` | state | A 32-byte key followed by the eight-byte little-endian generator counter |

### Returns

- Returns zero. The topic slot holds the updated fanout count at offset 296.

### Caller must

- Give the function six disjoint, eight-byte-aligned buffers and private stack storage. Keep the peer table stable and give the function exclusive access to the remaining buffers.
- Supply at most 65,536 peers and a stride of 64 times the topic capacity, from 64 to 4,194,304 bytes. The column spans at least `(n - 1) * stride + 64` bytes for a nonempty table. An empty column needs no accessible bytes.
- Supply a live topic without a local subscription. Keep its count consistent with the membership bits. Each fanout member must subscribe to the topic. Meet the [candidate](#function-libp2p_candidates) and [shuffle](#function-libp2p_shuffle) storage and generator requirements.

### Function does

- Computes elapsed milliseconds since the last publication at topic offset 304 by unsigned subtraction modulo 2⁶⁴. If elapsed time exceeds the lifetime, clears the fanout and applies the [topic release rule](#function-libp2p_topic_tidy) with a zero fanout count.
- Otherwise retains ready subscribers already in the fanout who meet the publish threshold. If their count falls below the target, shuffles the remaining eligible indices and adds as many as needed or available. A lower target alone does not remove eligible members.
- Updates membership bit 2 and the fanout count. It may overwrite transfer words 0, 2 and 3 and the first `n` list entries. Only a refill can advance the generator counter.

### Function never

- Allocates storage, calls the OS or retains a borrowed pointer.

### Limits

- Including callees, allow 704 stack bytes on ARM64, 776 bytes below the entry stack pointer plus the eight-byte return address on x86-64, and 752 bytes on RISC-V.
- At most `104 + 30*n` local instructions, two scans bounded by `10 + 96*n` instructions each and one [shuffle](../models/shuffle.md#bounds-and-call-composition) of at most `n` indices.

### ABI

- Role: L0.
- Symbol: `libp2p_fanout_maintain`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `peers`, `column`, `transfer`, `list`, `topic`, `drbg`.

### Reference

- The [Lean reference](../../lean/Reference/FanoutMaintain.lean) defines expiry, member selection, topic usage and counter updates.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/fanout-maintain.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.FanoutMaintain.ARM64.equal`](../../lean/Proofs/FanoutMaintainARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/FanoutMaintainARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.FanoutMaintain.X86_64.equal`](../../lean/Proofs/FanoutMaintainX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/FanoutMaintainX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.FanoutMaintain.RISCV64.equal`](../../lean/Proofs/FanoutMaintainRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/FanoutMaintainRISCV64Equal.lean) | Linux |

## Function `libp2p_emit_gossip`

Sends IHAVE gossip for a topic.

### Signature

```
libp2p_emit_gossip(topic)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `topic` | input | u64: a topic slot index |

### Function does

- Takes the IDs of the cached messages of the topic in the last `mcache_gossip` windows, at most `max_ihave_length` chosen at random.
- Sends them as IHAVE to max(`d_lazy`, `gossip_factor` x candidates) peers at random: peers not in the mesh or fanout, at or above `gossip_threshold`.
- A chosen peer that gets partial messages of the topic from us (`libp2p_wants_partial`) gets no IHAVE: PARTIAL_GOSSIP lists these peers, also when there are no IDs and we send partial messages on the topic.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 352 bytes on x86-64 (return address included), 352 bytes on ARM64, 368 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_emit_gossip`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `topic`.

## Function `libp2p_partial_flags`

Gives the partial flags of a peer in a topic.

### Signature

```
libp2p_partial_flags(state, query, output) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Aligned core state buffer containing the configuration and peer and subscription tables |
| `query` | input | Aligned 16-byte buffer with the u64 peer and topic indices at offsets 0 and 8 |
| `output` | output | Aligned 8-byte buffer for the u64 partial-message flags |

### Function does

- Stores 0 when local partial messages are disabled or the peer has no partial-message capability.
- Otherwise stores the request and support bits from the peer's subscription entry for the topic.
- Returns status 0. The caller supplies valid indices for the tables read on the selected path.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_partial_flags`, local to its object.
- Convention: section 6 of ARCHITECTURE.md.
- Argument order: `state`, `query`, `output`.

## Function `libp2p_wants_partial`

Tells whether we send a peer partial messages of a topic.

### Signature

```
libp2p_wants_partial(state, query, output) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | well-formed State, borrowed read-only |
| `query` | input | two u64 slot indices, peer then topic |
| `output` | output | one u64, 0 or 1 |

### Function does

- Reads the peer's subscription flags with `libp2p_partial_flags` and resolves the topic with `libp2p_topic_at`.
- Writes 1 if partial messaging is enabled, the peer negotiated the extension and requests partial messages for the topic, and the local topic supports sending them. Writes 0 otherwise. Returns status 0.

### Function never

- Makes an OS call or changes the input buffers.

### Limits

- Buffer starts are eight-byte aligned. The output is disjoint from the state, query, code and stack.
- The topic index identifies an existing topic. The peer index identifies an existing peer when partial messaging is enabled. Relevant table extents fit in the state.
- Stack below entry SP: 48 bytes on x86-64 including the nested return slot, 64 bytes on ARM64, and 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_wants_partial`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `query`, `output`.

## Function `libp2p_sends_partial`

Tells whether a peer sends us partial messages of a topic.

### Signature

```
libp2p_sends_partial(state, query, output) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | well-formed State, borrowed read-only |
| `query` | input | two u64 slot indices, peer then topic |
| `output` | output | one u64, 0 or 1 |

### Function does

- Reads the peer's subscription flags with `libp2p_partial_flags` and resolves the topic with `libp2p_topic_at`.
- Writes 1 if partial messaging is enabled, the peer negotiated the extension and supports sending partial messages for the topic, and the local topic requests them. Writes 0 otherwise. Returns status 0.

### Function never

- Makes an OS call or changes the input buffers.

### Limits

- Buffer starts are eight-byte aligned. The output is disjoint from the state, query, code and stack.
- The topic index identifies an existing topic. The peer index identifies an existing peer when partial messaging is enabled. Relevant table extents fit in the state.
- Stack below entry SP: 48 bytes on x86-64 including the nested return slot, 64 bytes on ARM64, and 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_sends_partial`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `query`, `output`.

## Function `libp2p_on_partial_peers`

Lists the peers of a topic to send partial messages to.

### Signature

```
libp2p_on_partial_peers(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`PartialPeersEvent`](#type-partialpeersevent) |

### Function does

- A topic we subscribe to: keeps the mesh peers with `libp2p_wants_partial` or `libp2p_sends_partial`.
- Else: keeps the fanout peers (`libp2p_fanout_list`) that want partial messages.
- Gives PARTIAL_PEERS with each peer and its `LIBP2P_PARTIAL_*` flags; the list is empty when the topic table is full.

### Function never

- Makes an OS call.

### Limits

- Own stack use is 640 bytes on x86-64 including the return address, 704 bytes on ARM64 and 656 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_on_partial_peers`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `event`.

## Function `libp2p_on_partial_send`

Selects the permitted fields of a partial message for one peer and attempts to queue the RPC.

### Signature

```
libp2p_on_partial_send(state, request, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Instance state |
| `request` | state | 600-byte dispatch record |
| `event` | input | [PartialSendEvent](#type-partialsendevent) |

The dispatch record contains a topic lookup key at offset 0, the peer handle at 272, the message length at 280 and the metadata length at 288. Two 152-byte [partial RPC records](#function-libp2p_gs_send_partial) begin at 296 and 448. The first describes the topic, group and metadata. The second describes the topic, group, message and any metadata. Only a selected record needs a valid descriptor list. The event contains the actual field bytes.

### Returns

- Status zero covers all outcomes, including a skipped peer, an empty selection, allocation failure and queue rejection.

### Caller must

- Provide separate eight-byte-aligned regions with independently checked extents and exclusive access to both state buffers.
- Validate the event and prepare the key, lengths and field descriptors in the dispatch record. Topic length is at most 256 bytes.
- Maintain valid peer, topic and subscription tables and the [RPC allocation and publication conditions](../models/gs-send-partial.md).

### Function does

- Skip disabled partial messaging, stale handles, disconnected peers and peers without the extension.
- Include a nonempty message only for a matching topic with the request bit set. Keep any nonempty metadata even if the message is omitted.
- Skip an empty selection. Otherwise write the checked peer offset in the chosen record and call the partial RPC sender.

### Function never

- Changes the event, retains an event pointer or makes an OS call.

### Effects

The sender updates the selected record and the instance heap and queue according to its reservation and publication rules. A skipped send preserves both state buffers. The caller may reuse the dispatch storage on return.

### Limits

The local stack uses 80 bytes on each ISA including the x86-64 return address. The handler performs at most one topic lookup and one send. The [model](../models/on-partial-send.md) gives the instruction bounds and callee assumptions.

### ABI

- Role: L0.
- Symbol: `libp2p_on_partial_send`, local to its object.
- Convention: section 6 core ABI with a u64 status.
- Argument order: pointers to state, request and event.

### Reference

See the [field selection and dispatch definition](../../lean/Reference/OnPartialSend.lean).

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/on-partial-send.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.OnPartialSend.ARM64.equal`](../../lean/Proofs/OnPartialSendARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnPartialSendARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnPartialSend.X86_64.equal`](../../lean/Proofs/OnPartialSendX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnPartialSendX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnPartialSend.RISCV64.equal`](../../lean/Proofs/OnPartialSendRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnPartialSendRISCV64Equal.lean) | Linux |

## Function `libp2p_on_partial_score`

Applies the application's verdict on partial message data.

### Signature

```
libp2p_on_partial_score(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | in/out | Mutable instance buffer |
| `request` | input | Separate 288-byte buffer, aligned to eight bytes |

The event dispatcher packs a checked [PartialScoreEvent](#type-partialscoreevent) into the step workspace. The request starts with the topic length at byte 0 and its FNV-1a hash at byte 8. The name occupies up to 256 bytes starting at byte 16. The peer handle is at byte 272 and the verdict is at byte 280. Integer fields are little-endian u64 values.

### Caller must

- Provide exclusive access to state, a stable request and a private stack. Ensure the peer table, topic table and peer-topic matrix are valid.
- Supply the checked topic bytes and their hash, and either `LIBP2P_ACCEPT` or `LIBP2P_REJECT`. Meet the memory and floating-point conditions of the selected scoring routine.

### Function does

- Checks the peer index, generation and connected status before searching the topic table by name.
- For ACCEPT, calls `libp2p_score_delivery` with first credit one. This is the single sender case of `libp2p_score_valid`.
- For REJECT, calls `libp2p_score_invalid` with count one.
- Returns zero, including when the peer is stale or disconnected, the topic is absent or scoring is disabled.

### Function never

- Writes the request or makes an OS call.

### Limits

- Uses 80 bytes of stack on each ISA, including the x86-64 return address and excluding nested calls. RISC-V delivery uses another 64 bytes below this frame.

### ABI

- Role: L0.
- This local function takes the state pointer first and the request pointer second under the section 6 core calling convention. It returns a u64 status.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/on-partial-score.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.OnPartialScore.ARM64.equal`](../../lean/Proofs/OnPartialScoreARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnPartialScoreARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnPartialScore.X86_64.equal`](../../lean/Proofs/OnPartialScoreX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnPartialScoreX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnPartialScore.RISCV64.equal`](../../lean/Proofs/OnPartialScoreRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnPartialScoreRISCV64Equal.lean) | Linux |

## Type `Topic`

One topic: our subscription, its mesh and fanout, its score parameters.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `used` | u64 | 1 while the slot is in use |
| 8 | `flags` | u64 | TF_SUBSCRIBED, TF_PARAMS, TF_REQUESTS_PARTIAL, TF_SUPPORTS_PARTIAL |
| 16 | `len` | u64 | Bytes of the name |
| 24 | `hash` | u64 | FNV-1a 64 of the name |
| 32 | `name` | 256 bytes | The name |
| 288 | `mesh` | u64 | Peers in the mesh |
| 296 | `fanout` | u64 | Peers in the fanout |
| 304 | `fanout_last` | u64 | ms: our last publish |
| 312 | `peers` | u64 | Peers subscribed |
| 320 | `params` | [`TopicParams`](scoring.md#type-topicparams) | Score parameters, with TF_PARAMS |

### Rules

- A slot is taken for a topic we join, a topic a peer subscribes to, or score parameters; it is freed when none is left.


## Type `PeerTopic`

The state of one peer in one topic.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `flags` | u64 | PTF_SUBSCRIBED, PTF_MESH, PTF_FANOUT, PTF_REQUESTS_PARTIAL, PTF_SUPPORTS_PARTIAL |
| 8 | `graft_time` | u64 | ms |
| 16 | `backoff` | u64 | ms: no GRAFT before then |
| 24 | `first` | f64 | P2 counter |
| 32 | `mesh_del` | f64 | P3 counter |
| 40 | `mesh_fail` | f64 | P3b counter |
| 48 | `invalid` | f64 | P4 counter |

### Rules

- Entries are zeroed when the peer slot is freed.
- An entry is 64 bytes.


## Type `SeenEntry`

A message ID the node has seen, and its verdict.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `id_len` | u64 | Bytes of the ID |
| 8 | `id` | 32 bytes | The ID |
| 40 | `time` | u64 | ms: first seen |
| 48 | `status` | u64 | SS_PENDING, SS_VALID, SS_INVALID or SS_IGNORED |
| 56 | `validated` | u64 | ms |
| 64 | `topic` | u32 | The topic slot index |
| 68 | `count` | u32 | Deliverers in `peers` |
| 72 | `peers` | 12 u16 | Peers that sent it while it was judged |

### Rules

- The seen cache is a ring of `seen_capacity` entries with a hash index; the oldest goes first.


## Type `DontWantEntry`

A message ID a peer sent in IDONTWANT.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `hb` | u64 | The heartbeat number when it came |
| 8 | `id_len` | u64 | Bytes of the ID; 0: empty |
| 16 | `id` | 32 bytes | The ID |

### Rules

- Each peer has a ring of `dontwant_slots` entries; a new ID goes over the oldest.
- An entry counts for `dontwant_ttl` heartbeats.


## Type `CacheEntry`

A message kept for IWANT and gossip.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `id_len` | u64 | Bytes of the ID |
| 8 | `id` | 32 bytes | The ID |
| 40 | `topic` | u64 | The topic slot index |
| 48 | `data` | u64 | Heap offset |
| 56 | `data_len` | u64 | Bytes of the data |
| 64 | `window` | u64 | Heartbeat number when it was put |
| 72 | `used` | u64 | 1 while the entry is in use |
| 80 | `tx` | 2 bits x max_peers | 2 bits for each peer: IWANT answers sent |

### Rules

- The cache is a ring of `mcache_capacity` entries with a hash index; an entry leaves after `mcache_len` heartbeats, or when the ring is full.


## Type `Pending`

A received message that waits for its ID and verdict.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `gen` | u32 | Generation of the slot |
| 4 | `state` | u32 | PDS_FREE, PDS_WAIT_ID or PDS_WAIT_VERDICT |
| 8 | `peer` | u64 | The peer slot index of the sender |
| 16 | `topic` | u64 | The topic slot index |
| 24 | `data` | u64 | Heap offset |
| 32 | `data_len` | u64 | Bytes of the data |
| 40 | `time` | u64 | ms: when it came |
| 48 | `id_len` | u64 | Bytes of the ID |
| 56 | `id` | 32 bytes | The ID |
| 88 | `seen` | u64 | The seen entry, once the ID came |

### Rules

- Its handle is the handle of MESSAGE, MESSAGE_ID, MESSAGE_STATUS and VALIDATION.


## Type `Promise`

A message a peer announced with IHAVE and that we asked for.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `peer` | u64 | NONE when unused |
| 8 | `deadline` | u64 | ms: the message is due by then |
| 16 | `id_len` | u64 | Bytes of the ID |
| 24 | `id` | 32 bytes | The ID |

### Rules

- A promise past its deadline costs the peer a behaviour penalty in the heartbeat.


## Type `SubscribeEvent`

The application joins a topic.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `topic_len` | u64 | Bytes of the topic, 1 to `LIBP2P_MAX_TOPIC` |
| 24 | `topic` | `topic_len` bytes | The topic |

### Rules

- Kind `LIBP2P_EVENT_SUBSCRIBE`; the size covers the topic.
- A request that changes nothing does nothing.


## Type `UnsubscribeEvent`

The application leaves a topic.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `topic_len` | u64 | Bytes of the topic, 1 to `LIBP2P_MAX_TOPIC` |
| 24 | `topic` | `topic_len` bytes | The topic |

### Rules

- Kind `LIBP2P_EVENT_UNSUBSCRIBE`; the size covers the topic.
- A request that changes nothing does nothing.


## Type `PublishEvent`

The application publishes a message.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `id_len` | u64 | Bytes of the message ID, 1 to `LIBP2P_MAX_MSG_ID` |
| 24 | `id` | 32 bytes | The message ID |
| 56 | `topic_len` | u64 | Bytes of the topic, 1 to `LIBP2P_MAX_TOPIC` |
| 64 | `data_len` | u64 | Bytes of the data, at most `max_data` |
| 72 | `topic` | `topic_len` bytes | The topic; the data follows at the next multiple of 8 |

### Rules

- Kind `LIBP2P_EVENT_PUBLISH`; the size covers the topic and the data.
- The application computes the message ID, as the consensus specs define it.
- It ends in PUBLISHED; a message whose ID is seen is not sent and gives 0 peers.


## Type `MessageIdEvent`

The application gives the ID of a received message.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `handle` | u64: a handle ([`Handle`](node.md#type-handle)) | The message |
| 24 | `id_len` | u64 | Bytes of the ID, 1 to `LIBP2P_MAX_MSG_ID` |
| 32 | `id` | 32 bytes | The ID |

### Rules

- Kind `LIBP2P_EVENT_MESSAGE_ID`, size at least `LIBP2P_EV_MSG_ID_SIZE`.
- It answers MESSAGE; MESSAGE_STATUS follows.
- A stale handle does nothing.


## Type `ValidationEvent`

The application judges a message.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `handle` | u64: a handle ([`Handle`](node.md#type-handle)) | The message |
| 24 | `result` | u64 | `LIBP2P_ACCEPT`, `LIBP2P_REJECT` or `LIBP2P_IGNORE` |

### Rules

- Kind `LIBP2P_EVENT_VALIDATION`, size at least `LIBP2P_EV_VALIDATION_SIZE`.
- It answers MESSAGE_STATUS new; the handle then stops working.
- A stale handle does nothing.


## Type `MessageAction`

A peer sent a message of a topic we subscribe to.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `handle` | u64: a handle ([`Handle`](node.md#type-handle)) | The message |
| 24 | `peer` | u64: a handle ([`Handle`](node.md#type-handle)) | The peer that sent it |
| 32 | `data_off` | u64 | Where the data is, from the start of the state |
| 40 | `data_len` | u64 | Bytes of the data |
| 48 | `topic_len` | u64 | Bytes of the topic |
| 56 | `topic` | `topic_len` bytes | The topic |

### Rules

- Kind `LIBP2P_ACTION_MESSAGE`; the size covers the topic.
- The data is valid until the next step.
- The application answers with MESSAGE_ID within `validation_ms`.


## Type `MessageStatusAction`

Tells the application what to do with a message.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `handle` | u64: a handle ([`Handle`](node.md#type-handle)) | The message |
| 24 | `status` | u64 | `LIBP2P_MSG_NEW`, `LIBP2P_MSG_DUPLICATE` or `LIBP2P_MSG_DROPPED` |

### Rules

- Kind `LIBP2P_ACTION_MESSAGE_STATUS`, size `LIBP2P_ACT_STATUS_SIZE`.
- NEW: judge it and send VALIDATION within `validation_ms`.
- DUPLICATE and DROPPED: drop it; the handle stops working.


## Type `PublishedAction`

A message of PUBLISH went out.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `id_len` | u64 | Bytes of the message ID |
| 24 | `id` | 32 bytes | The message ID |
| 56 | `peers` | u64 | Peers it was queued for |

### Rules

- Kind `LIBP2P_ACTION_PUBLISHED`, size `LIBP2P_ACT_PUB_SIZE`.
- Once for each PUBLISH.


## Type `PartialSubscribeEvent`

The application joins a topic, with partial flags.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `flags` | u64 | `LIBP2P_PARTIAL_REQUESTS`, `LIBP2P_PARTIAL_SUPPORTS`, both, or 0 |
| 24 | `topic_len` | u64 | Bytes of the topic, 1 to `LIBP2P_MAX_TOPIC` |
| 32 | `topic` | `topic_len` bytes | The topic |

### Rules

- Kind `LIBP2P_EVENT_PARTIAL_SUBSCRIBE`; the size covers the topic.
- Flags other than 0 need `partial_messages` on.
- REQUESTS implies SUPPORTS.
- On a topic we subscribe to, it changes the flags and peers hear the new SubOpts.


## Type `PartialPeersEvent`

The application asks which peers of a topic take part in partial messages.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `topic_len` | u64 | Bytes of the topic, 1 to `LIBP2P_MAX_TOPIC` |
| 24 | `topic` | `topic_len` bytes | The topic |

### Rules

- Kind `LIBP2P_EVENT_PARTIAL_PEERS`; the size covers the topic.
- It ends in PARTIAL_PEERS in the same step.


## Type `PartialSendEvent`

The application sends partial message data or metadata to one peer.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `peer` | u64: a handle ([`Handle`](node.md#type-handle)) | The peer |
| 24 | `topic_len` | u64 | Bytes of the topic, 1 to `LIBP2P_MAX_TOPIC` |
| 32 | `group_len` | u64 | Bytes of the group ID, at most `max_rpc` |
| 40 | `meta_len` | u64 | Bytes of the parts metadata, at most `max_rpc`; 0: none |
| 48 | `msg_len` | u64 | Bytes of the partial message, at most `max_rpc`; 0: none |
| 56 | `bytes` | bytes | The topic, the group ID, the metadata and the message, each at a multiple of 8 |

### Rules

- Kind `LIBP2P_EVENT_PARTIAL_SEND`; the size covers the bytes.
- The encoding of the group ID, the metadata and the message is the application's.
- A peer that does not want partial messages on the topic gets the metadata only.


## Type `PartialScoreEvent`

The application judges partial message data of a peer.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `peer` | u64: a handle ([`Handle`](node.md#type-handle)) | The peer |
| 24 | `result` | u64 | `LIBP2P_ACCEPT` or `LIBP2P_REJECT` |
| 32 | `topic_len` | u64 | Bytes of the topic, 1 to `LIBP2P_MAX_TOPIC` |
| 40 | `topic` | `topic_len` bytes | The topic |

### Rules

- Kind `LIBP2P_EVENT_PARTIAL_SCORE`; the size covers the topic.
- ACCEPT counts as a first delivery; REJECT as an invalid message.


## Type `PartialAction`

A peer sent a PartialMessagesExtension.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `peer` | u64: a handle ([`Handle`](node.md#type-handle)) | The peer that sent it |
| 24 | `flags` | u64 | The `LIBP2P_PARTIAL_*` flags of the peer on the topic |
| 32 | `topic_len` | u64 | Bytes of the topic |
| 40 | `group_off` | u64 | Where the group ID is, from the start of the state |
| 48 | `group_len` | u64 | Bytes of the group ID |
| 56 | `meta_off` | u64 | Where the parts metadata is; 0 with none |
| 64 | `meta_len` | u64 | Bytes of the parts metadata |
| 72 | `msg_off` | u64 | Where the partial message is; 0 with none |
| 80 | `msg_len` | u64 | Bytes of the partial message |
| 88 | `topic` | `topic_len` bytes | The topic |

### Rules

- Kind `LIBP2P_ACTION_PARTIAL`; the size covers the topic.
- The group ID, metadata and message are valid until the next step.
- It comes for any topic, also one we do not subscribe to.
- A message comes only on a topic we want partial messages on.


## Type `PartialPeersAction`

The peers of a topic to send partial messages to.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `topic_len` | u64 | Bytes of the topic |
| 24 | `count` | u64 | Peers in the list |
| 32 | `topic` | `topic_len` bytes | The topic; the list follows at the next multiple of 8: `count` pairs of a peer handle and its `LIBP2P_PARTIAL_*` flags |

### Rules

- Kind `LIBP2P_ACTION_PARTIAL_PEERS`; the size covers the topic and the list.
- It answers PARTIAL_PEERS.


## Type `PartialGossipAction`

Gossip peers of a heartbeat that get partial messages from us.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `topic_len` | u64 | Bytes of the topic |
| 24 | `count` | u64 | Peers in the list |
| 32 | `topic` | `topic_len` bytes | The topic; the list follows at the next multiple of 8: `count` peer handles |

### Rules

- Kind `LIBP2P_ACTION_PARTIAL_GOSSIP`; the size covers the topic and the list.
- The heartbeat gives it in place of IHAVE to these peers: the application may send them partial messages.


## Type `PeerTopicAction`

A peer joined or left a topic.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `peer` | u64: a handle ([`Handle`](node.md#type-handle)) | The peer |
| 24 | `subscribed` | u64 | 1 joined, 0 left |
| 32 | `topic_len` | u64 | Bytes of the topic |
| 40 | `topic` | `topic_len` bytes | The topic |

### Rules

- Kind `LIBP2P_ACTION_PEER_TOPIC`; the size covers the topic.
- Only for a change: a repeated subscription gives none.


## Test vectors

- The [candidate reference cases](../../verification/candidates/ReferenceVectors.lean) and [assembly vectors](../../verification/candidates/vectors.c) exercise 6,482 combinations of membership, readiness, score, stride and deadline, including empty and singleton tables.
- The [score reference cases](../../verification/sort-score/ReferenceVectors.lean) and [assembly vectors](../../verification/sort-score/vectors.c) check 5,837 lists against floating-point comparisons. Cases include repeated indexes, ties, subnormals, infinities and NaNs.
- The [seen eviction reference cases](../../verification/seen-drop-tail/ReferenceVectors.lean) and [direct vectors](../../verification/seen-drop-tail/vectors.c) check empty, partial and full rings, wraparound, collisions, reinsertion, guard bytes and unchanged inputs.
- The [index deletion reference cases](../../verification/idx-del/ReferenceVectors.lean) and [direct vectors](../../verification/idx-del/vectors.c) compare gap repair with reinsertion. They cover collisions, wraparound, absent entries, non-power-of-two capacities and lengths from 0 through 32.
- Scenarios of [tests/runner/runner.c](../../tests/runner/runner.c): gossip (6 nodes), gossip_lazy, scoring, secondary, idontwant (fewer duplicates with IDONTWANT, and a node of v1.1 only), partial (the Extensions control message, partial flags, PARTIAL_PEERS, PARTIAL_SEND, full messages routed around partial peers, PARTIAL_GOSSIP, and a node of v1.2 only).
- gossipsub-interop of libp2p/test-plans ([tests/gossipsub/](../../tests/gossipsub/)): networks shared with go, rust, jvm and nim, and partial message networks shared with go, rust and nim.
- The shell loop test ([tests/shell/loop.c](../../tests/shell/loop.c)): one message between two nodes on every OS.
- The live test on Ethereum mainnet ([tests/mainnet/](../../tests/mainnet/)): beacon blocks and attestations from peers of every client.

## Results

<!-- CI generates the tick table for each function here. -->

### `libp2p_peer_at`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_peer_idx`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_topic_at`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_topic_idx`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_pt`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_topic_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_topic_get`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_topic_tidy`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_gs_ready`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_idx_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_idx_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_idx_del`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_seen_args`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_seen_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_seen_drop_tail`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_seen_tail`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_seen_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_seen_args_keep`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_seen_expire`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mc_args`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_mc_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mc_tail`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_mc_drop_tail`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mc_put`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mc_shift`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mc_sent`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_pend`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_pend_free`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_pend_status`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_promise_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_promise_keep`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_promise_drop_peer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_dw_ring`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_dontwant`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gs_alloc`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gs_push`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_pb_head`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  | ✅ | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_gs_rpc`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gs_send_sub`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gs_send_ext`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gs_send_partial`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gs_send_msg`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gs_send_graft`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gs_send_prune`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gs_send_ids`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gs_idontwant`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gs_announce`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gossip_peer_up`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gossip_peer_down`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gossip_out_ready`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gossip_in_ready`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_gossip_rx`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_rpc_handle`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_field_bytes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_peer_topic`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_rpc_sub`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_rpc_msg`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_rpc_control`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_ctl_extensions`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_rpc_partial`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_backoff_secs`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_prune_to`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_ctl_graft`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_ctl_prune`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_ctl_ihave`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_ctl_iwant`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_ctl_idontwant`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mesh_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mesh_remove`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_candidates`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shuffle`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_subscribe`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_partial_subscribe`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_subscribe`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_fanout_clear_topic`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_unsubscribe`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_publish`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_fanout_list`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_message_id`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_validation`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_seen_delivered`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_gossip_timers`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_heartbeat`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_list_score`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_list_outbound`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_sort_score`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_add_from_list`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_mesh_maintain`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_keep_outbound`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_fanout_maintain`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_emit_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_partial_flags`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_wants_partial`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_sends_partial`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_on_partial_peers`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_partial_send`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_partial_score`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |
