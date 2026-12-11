# Connected peer lookup

`libp2p_peer` takes three explicit, aligned buffers. The first points to a
validated Node allocation, the second contains the little-endian 64-bit
handle, and the third receives a little-endian 64-bit Node-relative record
offset. Integer status is zero. The result is zero for an absent, out-of-range
or stale handle, or for a record whose four-byte state differs from
`PS_CONNECTED` (1). The caller converts only a nonzero result to its native
address. See the pinned [Node requirements](https://github.com/bitminetech/asm-libp2p/blob/6141eccdacf9237180aa0581804c0453cc2c0679/docs/reference/node.md).

The independent specification in `lean/Reference/Peer.lean` fixes the peer
record stride at 184 bytes and checks generation and connection state.
`lean/Proofs/PeerReference.lean` connects that specification to the checked
Slot result and proves that a nonzero candidate identifies a bounded,
eight-byte-aligned record header. The machine proofs require the validated
table extent independently of its stored offset and count. They require
suitable ordinary mapped memory for instruction fetch and for the declared
state, buffer and stack accesses. Their memory and trace proofs distinguish
the optional four-byte state read from the eight-byte descriptor, handle,
temporary and output accesses.

The wrappers use private frames of 88 bytes on x86-64, 80 bytes on ARM64,
and 64 bytes on RV64. The x86-64 proof also includes the Slot call's
eight-byte return slot and the wrapper caller's return-word read. The
original five callers each reserve or reuse a pair of adjacent eight-byte
aligned local slots. The partial-send and partial-score paths consume the
Peer result before reusing these slots for PeerIdx and TopicIdx.

The mapped call models and program requirements are in `lean/Models/Peer*`
and `lean/Requirements/Peer*`. The proofs compose the checked Slot
callee, cover finite disjoint memory interleavings, and check the first
return, visible trace, memory frame, timing class, and effects. The
architecture models use the existing x86Lean operational semantics, the
ARM64 model and the LeanRV64D Sail semantics, under their declared
user-memory mappings.

`verification/peer` checks a separately pinned expected import closure,
strict axiom allow-list, fresh Lean kernel replay, exact linked wrapper and
Slot images, and all five original incoming edges on each supported target.
The linked check encodes the actual verified PC-relative call and resolves
its destination to the Slot symbol. On x86-64 it also compares each scoped
decoded instruction with LLVM. Native lookup vectors exercise current,
stale, disconnected and out-of-range handles, including the last valid
record.
