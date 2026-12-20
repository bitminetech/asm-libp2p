# Peer scoring

Peer scores of gossipsub.

## Contents

### Functions

- [`libp2p_params`](#function-libp2p_params): gives the score parameters of a topic.
- [`libp2p_score`](#function-libp2p_score): computes the score of a peer.
- [`libp2p_ip_count`](#function-libp2p_ip_count): counts the peers on an IP.
- [`libp2p_score_all`](#function-libp2p_score_all): scores every connected peer.
- [`libp2p_behaviour_penalty`](#function-libp2p_behaviour_penalty): adds to the P7 counter.
- [`libp2p_score_invalid`](#function-libp2p_score_invalid): counts an invalid message.
- [`libp2p_score_delivery`](#function-libp2p_score_delivery): counts a valid delivery.
- [`libp2p_score_valid`](#function-libp2p_score_valid): scores an accepted message.
- [`libp2p_score_rejected`](#function-libp2p_score_rejected): scores a rejected message.
- [`libp2p_score_duplicate`](#function-libp2p_score_duplicate): scores a duplicate delivery.
- [`libp2p_score_mesh_leave`](#function-libp2p_score_mesh_leave): applies the mesh failure penalty.
- [`libp2p_decay`](#function-libp2p_decay): decays one counter.
- [`libp2p_score_decay`](#function-libp2p_score_decay): decays every counter.
- [`libp2p_on_app_score`](#function-libp2p_on_app_score): handles APP_SCORE.
- [`libp2p_on_topic_params`](#function-libp2p_on_topic_params): handles TOPIC_PARAMS.

### Types

- [`TopicParams`](#type-topicparams): the score parameters of a topic.
- [`AppScoreEvent`](#type-appscoreevent): the application score of a peer.
- [`TopicParamsEvent`](#type-topicparamsevent): the score parameters of a topic.

## Spec

- Document: [gossipsub-v1.1.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md), libp2p/specs at commit c750236; and [p2p-interface.md](https://github.com/ethereum/consensus-specs/blob/313cbfe561517a81eb11607fea7c6985e562eaa9/specs/phase0/p2p-interface.md), consensus-specs at commit 313cbfe.
- Section: Peer Scoring: the score function, P1 to P7, score thresholds, parameter decay.

## Function `libp2p_params`

Gives the State-relative byte offset of a topic's score parameters.

### Signature

```
libp2p_params(state, topic_index, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Eight-byte-aligned initialized State extent |
| `topic_index` | input | Eight-byte-aligned little-endian u64 index into the topic table |
| `result` | output | Eight-byte-aligned writable buffer for a little-endian u64 offset |

### Function does

- Writes the offset of the complete [`TopicParams`](#type-topicparams) record if the indexed topic is used, its flags include `TF_PARAMS`, and scoring is nonzero. Writes zero for all other outcomes. Returns status zero.
- Requires an index below the configured topic count. The maximum topic count is 4096. The aligned table begins beyond the fixed State header. The independently readable State extent includes the fixed header and complete configured table of 456-byte topics without address wraparound.
- Reads the public index and topic table offset, then the topic's usage and flags and the scoring configuration. The instruction path and data addresses are independent of the values of the three checks. The result exposes the record offset or absence. The score parameters themselves are never read.
- Preserves State and the input word. The result word is disjoint from State, the input word, code and return storage. Concurrent accesses require disjoint memory and their own permissions.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_params`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). Callers add their State address to a nonzero result.
- Argument order: `state`, `topic_index`, `result`.

## Function `libp2p_score`

Computes the GossipSub v1.1 score of a peer.

### Signature

```
libp2p_score(state, peer, now, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | State with the complete configured peer, topic and peer-topic tables |
| `peer` | input | [`Peer`](connections.md#type-peer) slot borrowed from `state` |
| `now` | input | Aligned 64-bit clock word |
| `result` | output | Aligned binary64 word separate from the inputs and private stack |

### Caller must

- Supply a valid state and an in-range peer slot. Keep the tables and clock stable throughout the call.
- Give the function exclusive access to the result and private stack. Supply the floating-point environment described in the [model assumptions](../models/score.md).

### Function does

- Writes positive zero when scoring is off. Otherwise visits the configured topics in index order and skips unused topics and topics without parameters.
- For a peer in the mesh, computes P1 from whole elapsed time quanta, capped at the configured maximum. Elapsed time uses unsigned 64-bit subtraction. A zero quantum means one. If elapsed time exceeds activation and deliveries fall below the threshold, adds the weighted squared deficit P3.
- Adds the weighted first deliveries P2, mesh failure P3b and squared invalid deliveries P4 in that order. Multiplies the subtotal by the topic weight and adds it to the running score.
- Applies a positive topic cap before adding the weighted application score P5. Adds the weighted square of the excess IP count P6 and the weighted square of excess behaviour P7 only above the respective thresholds.
- Rounds each binary64 operation separately to nearest with ties to even. The minima propagate NaNs and prefer negative zero over positive zero. NaN payloads follow the ISA profile.
- Writes the final score to `result` and returns status zero. Preserves all inputs.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 176 bytes on RISC-V. A nested x86-64 call uses another 8 bytes for its return address.

### ABI

- Role: L0.
- Symbol: `libp2p_score`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). All four arguments are buffer pointers.
- Argument order: `state`, `peer`, `now`, `result`.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/score.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.PeerScore.ARM64.equal`](../../lean/Proofs/PeerScoreARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerScoreARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerScore.X86_64.equal`](../../lean/Proofs/PeerScoreX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerScoreX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerScore.RISCV64.equal`](../../lean/Proofs/PeerScoreRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerScoreRISCV64Equal.lean) | Linux |

## Function `libp2p_ip_count`

Counts connected peers sharing a complete address and family for the [GossipSub P6 colocation factor](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md#the-score-function). The [leanp2p scoring reference](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub/Score.lean) supplies the scoring context. The [local reference](../../lean/Reference/IpCount.lean) specifies the count over the repository's fixed peer slots.

### Signature

```
libp2p_ip_count(state, address, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Initialized State with a complete peer table |
| `address` | input | 16 address bytes followed by a little-endian u64 family |
| `count` | output | One writable little-endian u64 |

### Function does

- Requires eight-byte-aligned buffers and a complete, aligned table of at most 65,535 slots of 184 bytes beyond the 2,008-byte header. All extents must fit without address wraparound.
- Reads the address once. The caller may borrow the address at byte 96 of a [Peer](connections.md#type-peer) slot. The count includes that slot if connected.
- Visits every slot. Reads the 32-bit phase at byte 4, then compares both address words and the family in order for connected slots. The trace can reveal the public table geometry and which comparison first failed.
- Writes the count and returns zero. The output must be separate from State, the query, code and return storage. Concurrent writes require independent permissions and disjoint access.

### Function never

- Modifies the input buffers or calls the OS.

### Limits

- Uses eight bytes for the return address on x86-64 and no stack on ARM64 or RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_ip_count` follows the core ABI in section 6 of ARCHITECTURE.md.
- The argument order is `state`, `address`, `count`. The caller `libp2p_score` supplies a private result word beside the saved floating-point total.

## Function `libp2p_score_all`

Scores every connected peer for the rest of the step.

### Signature

```
libp2p_score_all()
```

### Function does

- Writes `libp2p_score` of each connected peer to its slot.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_score_all`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).

## Function `libp2p_behaviour_penalty`

Adds to the behaviour penalty counter of a peer.

### Signature

```
libp2p_behaviour_penalty(counter, count)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `counter` | state | Pointer to the 8-byte aligned binary64 P7 field in a [`Peer`](connections.md#type-peer) slot |
| `count` | input | Pointer to an 8-byte aligned u64 count |

### Function does

- Converts the unsigned count to binary64, adds it to P7, writes the rounded sum back to the field, and returns status 0.
- Both operations use round-to-nearest, ties-to-even and gradual underflow under the default masked floating-point environment. Accrued exception flags remain set.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_behaviour_penalty`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `counter`, `count`.

## Function `libp2p_score_invalid`

Counts an invalid message of a peer in a topic.

### Signature

```
libp2p_score_invalid(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized [State](node.md#type-state) including topic and peer-topic tables |
| `request` | input | Three little-endian u64 words holding the peer index, topic index and constant one |

### Returns

- Zero, including when scoring is disabled or the topic has no parameters.

### Caller must

- Supply separate eight-byte-aligned buffers. Own the State exclusively and keep the 24-byte request readable throughout the call.
- Establish the table offsets, extents and slot bounds in the [layout requirements](../../lean/Requirements/ScoreInvalid.lean). Use the default floating-point environment.

### Function does

- Checks the scoring switch, the topic's used word and bit 1 of its flags. When all three tests succeed, adds one to the binary64 invalid-message counter at offset 48 of the selected peer-topic record.

### Function never

- Writes another field, modifies the request, allocates memory or invokes the OS.

### Effects

- Rounds to nearest with ties to even, preserving accrued exception flags. A skipped update leaves the flags and State unchanged.

### Limits

- At most 40 instructions on ARM64 and x86-64, and 641 on RISC-V. Only x86-64 needs stack space for the eight-byte return address.

### ABI

- Role: L0.
- The local symbol `libp2p_score_invalid` takes two pointers in signature order under the core ABI.

### Reference

- The [P4 reference](../../lean/Reference/ScoreInvalid.lean) combines the scoring configuration test, peer-topic layout and binary64 addition. See the [model and source pins](../models/score-invalid.md).

### Proofs

- `equal` covers the update and all skip paths, the ABI, bounds, exclusive ownership, public trace, timing profile, disclosure and effects.
- [Reference cases](../../verification/score-invalid/ReferenceVectors.lean) check offsets and rounding. [Direct vectors](../../verification/score-invalid/vectors.c) check all State and request bytes and accrued flags.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ScoreInvalid.ARM64.equal`](../../lean/Proofs/ScoreInvalidARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreInvalidARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreInvalid.X86_64.equal`](../../lean/Proofs/ScoreInvalidX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreInvalidX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreInvalid.RISCV64.equal`](../../lean/Proofs/ScoreInvalidRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreInvalidRISCV64Equal.lean) | Linux |

## Function `libp2p_score_delivery`

Credits the peer for a valid delivery on a topic.

### Signature

```
libp2p_score_delivery(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized [State](node.md#type-state) with topic and peer-topic tables |
| `request` | input | 24 bytes containing little-endian u64 peer index, topic index and first-delivery flag at offsets 0, 8 and 16 |

### Returns

- Zero, including when neither counter changes.

### Caller must

- Supply separate eight-byte-aligned buffers. Keep the request readable and immutable and own State exclusively throughout the call.
- Supply in-range indices, valid table geometry and a first-delivery flag of zero or one. Use the default floating-point environment.

### Function does

- Skips scoring if disabled, if the topic is unused or if the topic has no scoring parameters.
- On a first delivery, adds one to P2 and clamps the result to the topic's first-delivery cap. Independently, when the peer belongs to the mesh, adds one to P3 and clamps the result to the mesh-delivery cap.

### Function never

- Changes other State bytes, modifies the request, allocates memory or calls the OS.

### Effects

- Adds in binary64 with nearest-even rounding. The minimum propagates NaNs and chooses negative zero on a signed-zero tie. Exception flags accumulate across both updates.

### Limits

- At most two counter updates. Stack use including incoming return storage is zero bytes on ARM64, eight bytes on x86-64 and 64 bytes on RISC-V. RISC-V uses at most 1,328 modeled instructions including both additions.

### ABI

- Role: L0.
- The local symbol `libp2p_score_delivery` takes pointers to State and the request in signature order under the core ABI.

### Reference

- The [delivery reference](../../lean/Reference/ScoreDelivery.lean) specifies eligibility, rounding and capping. See the [model and source pins](../models/score-delivery.md).

### Proofs

- `equal` covers status, both counters, sticky flags, memory, ABI, termination, concurrency, public trace, disclosure, timing and effects.
- [Reference cases](../../verification/score-delivery/ReferenceVectors.lean) cover the independent gates and special values. [Direct vectors](../../verification/score-delivery/vectors.c) compare the entire State and request and check accrued flags.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ScoreDelivery.ARM64.equal`](../../lean/Proofs/ScoreDeliveryARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreDeliveryARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreDelivery.X86_64.equal`](../../lean/Proofs/ScoreDeliveryX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreDeliveryX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreDelivery.RISCV64.equal`](../../lean/Proofs/ScoreDeliveryRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreDeliveryRISCV64Equal.lean) | Linux |

## Function `libp2p_score_valid`

Credits the sender of an accepted message and peers that delivered it during validation.

### Signature

```
libp2p_score_valid(state, acceptance) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized [State](node.md#type-state) with topic and peer-topic tables |
| `acceptance` | input | A 48-byte record with little-endian u64 topic and count at offsets 0 and 8, six padding bytes and thirteen little-endian u16 peer indices starting at offset 22 |

### Returns

- Zero on all valid inputs, including skipped updates.

### Caller must

- Supply separate eight-byte-aligned buffers and exclusive State access. Keep the record readable and immutable. Use the default floating-point environment.
- Set the count to one through thirteen. Place the sender first, followed by up to twelve deliveries from the [seen entry](gossipsub.md#type-seenentry). Supply valid slots and table extents for each [counter call](#function-libp2p_score_delivery).

### Function does

- Visits the specified slots in order. Calls `libp2p_score_delivery` with the first-delivery flag set for the sender and clear for subsequent slots. Each mesh member receives a mesh update. Repeated indices see all prior updates, and both caps apply independently.

### Function never

- Writes the acceptance record, changes other State fields, allocates memory or invokes the OS.

### Effects

- Each enabled addition rounds to nearest with ties to even. Exception flags accumulate across calls.

### Limits

- At most thirteen calls. Stack use including nested return storage is 64 bytes on ARM64, 128 bytes on RISC-V and 72 bytes on x86-64 including the incoming return address.

### ABI

- Role: L0.
- The local symbol `libp2p_score_valid` takes two pointers in signature order under the core ABI.

### Reference

- The [acceptance reference](../../lean/Reference/ScoreValid.lean) applies the P2 and P3 rules to the ordered list. See the [model and source pins](../models/score-valid.md).

### Proofs

- `equal` covers the ordered updates, accrued flags, status, ABI, memory, termination, concurrency, public trace, disclosure, timing and effects.
- [Reference cases](../../verification/score-valid/ReferenceVectors.lean) cover distinct and repeated deliveries. [Direct vectors](../../verification/score-valid/vectors.c) compare the entire State and request and check floating-point flags.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ScoreValid.ARM64.equal`](../../lean/Proofs/ScoreValidARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreValidARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreValid.X86_64.equal`](../../lean/Proofs/ScoreValidX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreValidX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreValid.RISCV64.equal`](../../lean/Proofs/ScoreValidRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreValidRISCV64Equal.lean) | Linux |

## Function `libp2p_score_rejected`

Counts a rejected message for its sender and each peer that delivered it during validation.

### Signature

```
libp2p_score_rejected(state, rejection) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized [State](node.md#type-state) with topic and peer-topic tables |
| `rejection` | input | A 48-byte record with little-endian u64 topic and count at offsets 0 and 8, six padding bytes and thirteen little-endian u16 peer indices starting at offset 22 |

### Returns

- Zero on all valid inputs, including skipped updates.

### Caller must

- Supply separate eight-byte-aligned buffers and exclusive State access. Keep the record readable and immutable. Use the default floating-point environment.
- Set the count to one through thirteen. Place the sender first, followed by up to twelve deliveries from the [seen entry](gossipsub.md#type-seenentry). Supply valid slots and table extents for each [counter call](#function-libp2p_score_invalid).

### Function does

- Visits the specified slots in order. For each slot, calls `libp2p_score_invalid` with that peer, the topic and a count of one. Repeated slots use the counter left by the previous update.

### Function never

- Writes the rejection record, changes other State fields, allocates memory or invokes the OS.

### Effects

- Each enabled addition rounds to nearest with ties to even. Exception flags accumulate across calls.

### Limits

- At most thirteen calls. Stack use including nested return storage is 64 bytes on ARM64 and RISC-V and 72 bytes on x86-64 including the incoming return address.

### ABI

- Role: L0.
- The local symbol `libp2p_score_rejected` takes two pointers in signature order under the core ABI.

### Reference

- The [rejection reference](../../lean/Reference/ScoreRejected.lean) applies the P4 update to every delivery. See the [model and source pins](../models/score-rejected.md).

### Proofs

- `equal` covers the ordered updates, accrued flags, status, ABI, memory, termination, concurrency, public trace, disclosure, timing and effects.
- [Reference cases](../../verification/score-rejected/ReferenceVectors.lean) cover distinct and repeated deliveries. [Direct vectors](../../verification/score-rejected/vectors.c) compare the entire State and request and check floating-point flags.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ScoreRejected.ARM64.equal`](../../lean/Proofs/ScoreRejectedARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreRejectedARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreRejected.X86_64.equal`](../../lean/Proofs/ScoreRejectedX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreRejectedX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreRejected.RISCV64.equal`](../../lean/Proofs/ScoreRejectedRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreRejectedRISCV64Equal.lean) | Linux |

## Function `libp2p_score_duplicate`

Scores a message a peer sent that was seen before.

### Signature

```
libp2p_score_duplicate(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | in/out | Mutable instance buffer |
| `request` | input | Separate 40-byte buffer aligned to eight bytes |

The message ID handler supplies five little-endian u64 words in order. They hold the delivering peer index, deliverer count, membership result, offset of the [SeenEntry](gossipsub.md#type-seenentry) from the start of state, and current time in milliseconds.

### Caller must

- Provide a stable request, exclusive access to state and private stack space. Use a valid peer index that fits in 16 bits, a valid topic table and peer-topic matrix, and a complete, aligned seen entry after the matrix.
- Match the entry's count, at most twelve. For a pending entry use the result of `libp2p_seen_delivered` on that peer and the current list. Meet the memory and arithmetic conditions of the selected scorer.

### Function does

- For a pending message, appends the peer and increments the count if the peer is absent and the list has room.
- For a valid message, calls `libp2p_score_delivery` without first-delivery credit when unsigned elapsed milliseconds since validation are at most `mesh_window_ms`. The subtraction wraps at 64 bits.
- For an invalid message, calls `libp2p_score_invalid` with count one. Both scorers check the configuration before updating counters.
- Leaves ignored messages unchanged and returns zero on every path.

### Function never

- Writes the request, changes the topic index or makes an OS call.

### Limits

- Uses 80 bytes of stack on each ISA, including the x86-64 return address and excluding nested calls. RISC-V delivery uses another 64 bytes below this frame.

### ABI

- Role: L0.
- This local function takes the state pointer first and the request pointer second under the section 6 core convention. It returns a u64 status.
### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/score-duplicate.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ScoreDuplicate.ARM64.equal`](../../lean/Proofs/ScoreDuplicateARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreDuplicateARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreDuplicate.X86_64.equal`](../../lean/Proofs/ScoreDuplicateX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreDuplicateX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreDuplicate.RISCV64.equal`](../../lean/Proofs/ScoreDuplicateRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreDuplicateRISCV64Equal.lean) | Linux |

## Function `libp2p_score_mesh_leave`

Charges the mesh failure penalty when a peer leaves a topic.

### Signature

```
libp2p_score_mesh_leave(cell, topic, now, scoring) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `cell` | state | 64-byte peer-topic record |
| `topic` | input | 456-byte topic record |
| `now` | input | Little-endian u64 time in milliseconds |
| `scoring` | input | Little-endian u64 scoring switch |

### Returns

- Returns zero on every valid call.

### Caller must

- Provide eight-byte aligned pointers with the entire declared lengths available and keep all inputs stable.
- Own the cell exclusively and keep it separate from the other arguments. Supply private stack space disjoint from the records.
- Use round-to-nearest, ties-to-even with gradual underflow and masked floating-point exceptions.

### Function does

- Tests whether scoring is enabled, the topic is used, bit 1 is set in both the topic and cell flags and the unsigned elapsed time since graft strictly exceeds the activation interval.
- When those tests pass and deliveries are below the threshold, adds the squared delivery deficit to the mesh failure counter at cell offset 40.

### Function never

- Makes an OS call or allocates memory.

### Effects

- Preserves unrelated record bytes. Floating-point exceptions accumulate in the target status flags.
- The caller must charge a departure only once.

### Limits

- Executes at most 25 instructions on ARM64, 27 on x86-64 and 990 on RISC-V including the call to `libp2p_decay`.
- Uses no stack on ARM64, eight bytes on x86-64 including the return address and 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_score_mesh_leave`, local to its object.
- Convention: core ABI.
- Pass pointers in the order `cell`, `topic`, `now`, `scoring`.

### Reference

- The [mesh failure reference](../../lean/Reference/ScoreMeshLeave.lean) defines the tests and the three separately rounded operations.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/score-mesh-leave.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ScoreMeshLeave.ARM64.equal`](../../lean/Proofs/ScoreMeshLeaveARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreMeshLeaveARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreMeshLeave.X86_64.equal`](../../lean/Proofs/ScoreMeshLeaveX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreMeshLeaveX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreMeshLeave.RISCV64.equal`](../../lean/Proofs/ScoreMeshLeaveRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreMeshLeaveRISCV64Equal.lean) | Linux |

## Function `libp2p_decay`

Multiplies one counter by its decay factor and snaps a sufficiently small result to zero.

### Signature

```
libp2p_decay(counter, factor, threshold) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `counter` | state | 8-byte aligned binary64 |
| `factor` | input | 8-byte aligned binary64 |
| `threshold` | input | 8-byte aligned binary64 |

The counter is disjoint from both read-only inputs. The five calls borrow four counters from the peer-topic record and the behavior penalty from the peer record, with factors in the topic parameters and fixed configuration. Each borrows the fixed configuration's decay threshold.

### Function does

- Rounds the binary64 product to nearest with ties to even and gradual underflow, as required by the [shell floating-point environment](shell.md#os-calls).
- Writes positive zero if the absolute rounded product is strictly below the threshold. Equality and unordered comparisons keep the product, including the sign of zero.
- Preserves each ISA's exceptional result behavior and accrued floating-point flags. The RISC-V implementation uses integer operations and explicitly accrues the RV64D flags under the specified rounding environment.

The floating-point environment uses round-to-nearest-even, gradual underflow, and masked traps. Incoming exception flags may be set. The leaf accrues exceptions without changing the control mode. All three binary64 operands may hold arbitrary bit patterns. The NaN payload rules follow the original instructions on each ISA.

The counter, factor, threshold, and their addresses are public to the invoking scorer for this leaf's observation model. The instruction path can expose distinctions among those operands. The call grants one write to the counter and leaves the factor and threshold read-only. The architectural trace counts retired instructions and records their data addresses. Its instruction count does not bound processor cycles.

The pinned scoring references specify multiplication and a strict cutoff. The local binary64 format supplies the rounding and absolute-value rules. [Pinned GossipSub decay](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md#parameter-decay) · [Pinned leanp2p decay counter](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub/Score.lean#L363-L367)

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_decay`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `counter`, `factor`, `threshold`.
- Status: 0 after updating the counter.

## Function `libp2p_score_decay`

Decays the score counters of every connected or retained peer.

### Signature

```
libp2p_score_decay(state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Eight-byte-aligned initialized State with peer, topic and peer-topic tables |

### Returns

- Status zero after completing the scan, including when the peer table is empty.

### Caller must

- Provide exclusive access to the valid state and its tables. Keep state separate from the private stack, code and return addresses. Meet the floating-point requirements of [the decay primitive](#function-libp2p_decay).

### Function does

- Skip unused peer slots. For each remaining peer, apply [decay](#function-libp2p_decay) to P2, P3, P3b and P4 for each topic with active scoring parameters, then to P7 once for that peer.

### Function never

- Makes an OS call or allocates memory.

### Limits

- Stack of its own is 32 bytes on x86-64 including the incoming return address, 16 bytes on ARM64 and 64 bytes on RISC-V. A nested x86-64 call uses another eight bytes.

### ABI

- Role: L0.
- Symbol: `libp2p_score_decay`, local to its object.
- Convention: the core ABI in section 6 of ARCHITECTURE.md. State enters in x0, rdi or a0 and status returns in x0, rax or a0 on ARM64, x86-64 or RISC-V respectively.

### Proofs

- `equal` covers the reference result, state and resource safety, calling convention, concurrency, termination, public trace and effects under the [model assumptions](../models/score-decay.md).

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.ScoreDecay.ARM64.equal`](../../lean/Proofs/ScoreDecayARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreDecayARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreDecay.X86_64.equal`](../../lean/Proofs/ScoreDecayX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreDecayX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.ScoreDecay.RISCV64.equal`](../../lean/Proofs/ScoreDecayRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/ScoreDecayRISCV64Equal.lean) | Linux |

## Function `libp2p_on_app_score`

Sets the application-specific peer score P5.

### Signature

```
libp2p_on_app_score(state, scoreIn) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Aligned initialized State, with a well-formed peer table |
| `scoreIn` | input | Eight-byte-aligned 16-byte payload of an [`AppScoreEvent`](#type-appscoreevent), starting at its peer handle |

### Returns

- Status zero whether or not the handle selects a connected peer.

### Caller must

- Provide a valid initialized State, including a bounded peer table with the recorded layout and live-generation fields.
- Keep the score payload readable and stable, and grant exclusive write access to State for this call.
- Supply the full aligned stack and valid return address described in the [model notes](../models/on-app-score.md). Keep the stack, input, State and executable ranges separate.

### Function does

- Resolves the handle through [`libp2p_peer`](node.md#function-libp2p_peer), which requires a matching generation and a connected peer.
- On a hit, copies the eight raw score bytes into the selected peer's `app_score` at offset 120. On a miss, leaves every State byte intact.
- Returns status zero on a hit or miss. The dispatcher supplies the checked event payload directly.

### Function never

- Writes to another peer or changes State on a miss.
- Interprets the score as a floating-point operand or calls an OS service.

### Effects

- On a hit, only the selected eight-byte score changes in State. Stack scratch space and caller-saved registers can change.

### Limits

- Stack of its own, including the x86-64 return address, is 64 bytes on x86-64, 48 bytes on ARM64 and 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_on_app_score`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- The writable State extent is disjoint from the input payload, code and the complete call stack.

### Reference

P5 is assigned by the application for the individual peer. The local ABI stores its binary64 representation as raw bits. [Pinned GossipSub score function](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md#the-score-function) · [Pinned leanp2p P5 term](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub/Score.lean#L355-L361)

### Proofs

The `equal` claim covers the [reference update](../../lean/Reference/OnAppScore.lean), ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects. The target statements quantify over the handler and peer call displacements. CI resolves each displacement in the linked image. Linux supports all three ISAs. Windows and macOS support ARM64 and x86-64.

| Registered theorem | Expected statement |
|---|---|
| `Libp2p.OnAppScore.ARM64.equal` | [`PlacementClaim`](../../lean/Requirements/OnAppScoreARM64Equal.lean) |
| `Libp2p.OnAppScore.X86_64.equal` | [`PlacementClaim`](../../lean/Requirements/OnAppScoreX86_64Equal.lean) |
| `Libp2p.OnAppScore.RISCV64.equal` | [`PlacementClaim`](../../lean/Requirements/OnAppScoreRISCV64Equal.lean) |

## Function `libp2p_on_topic_params`

Sets the score parameters of a topic.

### Signature

```
libp2p_on_topic_params(state, request, index) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Node state with a [topic table](gossipsub.md#type-topic) |
| `request` | input | 440-byte initialization template derived from a [TopicParamsEvent](#type-topicparamsevent) |
| `index` | output | One little-endian u64 slot index or `NONE` |

### Returns

- Zero, including when the table has no free slot. The output identifies the affected record or reports `NONE`.

### Caller must

- Apply the alignment, extents, ownership, public data and table layout rules of [topic allocation](gossipsub.md#function-libp2p_topic_get). Supply separate eight-byte aligned buffers.
- Supply the length, digest and up to 256 bytes of topic name as for topic allocation. Zero the remaining space through offset 303. Place all seventeen [parameter words](#type-topicparams) at offsets 304 through 439.
- Keep the request stable and hold the state and result exclusively. The dispatcher validates event extents and prepares the template from the event before entry.

### Function does

- Find the first occupied matching name, comparing the tag and every name byte. Set the parameters flag and replace all seventeen parameter words. Keep the counters, other flag bits and other fields unchanged.
- On a miss, initialize the first unused slot, including the parameters flag and values. Leave the state unchanged when full.

### Function never

- Call another function or the OS, retain a borrowed argument, or update another record.

### Effects

- Writes only the selected record and index. The enclosing operation owns commit and rollback.

### Limits

- Own stack use is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- With *k* slots and *n* name bytes, the instruction bound is `(10*(n+8)+21)*k+400`.

### ABI

- Role: L0.
- The local symbol `libp2p_on_topic_params` follows the core ABI. It takes pointers to the state, request and index in that order.

### Reference

- [Lean reference](../../lean/Reference/OnTopicParams.lean) and [model assumptions](../models/on-topic-params.md).
- [Direct vectors](../../verification/on-topic-params/vectors.c) and [Lean cases](../../verification/on-topic-params/ReferenceVectors.lean) check the entire state, including untouched fields and replacement of previous parameters.

### Proofs

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.OnTopicParams.ARM64.equal`](../../lean/Proofs/OnTopicParamsARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnTopicParamsARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnTopicParams.X86_64.equal`](../../lean/Proofs/OnTopicParamsX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnTopicParamsX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.OnTopicParams.RISCV64.equal`](../../lean/Proofs/OnTopicParamsRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/OnTopicParamsRISCV64Equal.lean) | Linux |

## Type `TopicParams`

The score parameters of one topic (gossipsub v1.1).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `weight` | f64 | Topic weight |
| 8 | `time_weight` | f64 | w1 |
| 16 | `time_quantum_ms` | u64 | P1 counts whole quanta; 0 counts as 1 |
| 24 | `time_cap` | f64 | Cap of P1 |
| 32 | `first_weight` | f64 | w2 |
| 40 | `first_decay` | f64 | Decay of P2 |
| 48 | `first_cap` | f64 | Cap of P2 |
| 56 | `mesh_weight` | f64 | w3 |
| 64 | `mesh_decay` | f64 | Decay of P3 |
| 72 | `mesh_threshold` | f64 | P3 counts below it |
| 80 | `mesh_cap` | f64 | Cap of the P3 counter |
| 88 | `mesh_activation_ms` | u64 | Time in the mesh before P3 counts |
| 96 | `mesh_window_ms` | u64 | A duplicate this soon after the verdict is a mesh delivery |
| 104 | `fail_weight` | f64 | w3b |
| 112 | `fail_decay` | f64 | Decay of P3b |
| 120 | `invalid_weight` | f64 | w4 |
| 128 | `invalid_decay` | f64 | Decay of P4 |

### Rules

- A topic has no topic score until it gets parameters.
- Weights of penalties (w3, w3b, w4) are negative in the consensus specs; the library takes any value.
- A set is `LIBP2P_TP_SIZE` bytes.


## Type `AppScoreEvent`

The application sets the application-specific score of a peer (P5).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `peer` | u64: a handle ([`Handle`](node.md#type-handle)) | The peer |
| 24 | `score` | f64 | P5 |

### Rules

- Kind `LIBP2P_EVENT_APP_SCORE`, size at least `LIBP2P_EV_SCORE_SIZE`.
- The score holds until the next APP_SCORE, also while the peer is retained.


## Type `TopicParamsEvent`

The application sets the score parameters of a topic.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `topic_len` | u64 | Bytes of the topic, 1 to `LIBP2P_MAX_TOPIC` |
| 24 | `params` | [`TopicParams`](#type-topicparams) | The parameters |
| 160 | `topic` | `topic_len` bytes | The topic |

### Rules

- Kind `LIBP2P_EVENT_TOPIC_PARAMS`; the size covers the topic.
- Later parameters replace earlier ones; the counters stay.


## Test vectors

- Scenarios of [tests/runner/runner.c](../../tests/runner/runner.c): scoring (rejected messages and a low application score put a peer below the thresholds: its messages are not heard, and messages no longer go to it), gossip.
- Expected results: the transcript digests, the same on x86-64, ARM64 and RISC-V, so the floating point steps agree.

## Results

<!-- CI generates the tick table for each function here. -->

### `libp2p_params`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_score`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_ip_count`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_score_all`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_behaviour_penalty`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_score_invalid`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_score_delivery`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_score_valid`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_score_rejected`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_score_duplicate`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_score_mesh_leave`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_decay`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_score_decay`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_app_score`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_on_topic_params`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |
