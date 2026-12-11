# Peer connection count model

[`libp2p_peer_conns`](../reference/connections.md#function-libp2p_peer_conns)
counts all OPEN slots for the selected peer, including secondary connections.
The caller passes explicit, aligned state, peer-index, and result pointers. The
result buffer receives a little-endian u64, and the integer register returns
status zero. The count is at most the number of State connection slots.

[`Reference.PeerConns`](../../lean/Reference/PeerConns.lean) takes the length of
the filtered table. It uses the [State layout](../reference/node.md#type-state)
and the readable extent and 65,536-slot bound shared with PeerOther. Other bytes
in each slot are outside the function's input. The execution reads the peer
field only for an OPEN record and writes the result after visiting every slot.

The checked ARM64, x86-64, and RV64 instruction models establish
`Baseline.Equal`, including the exact public address and instruction trace,
a first normal return, memory and ABI preservation, and finite schedules of
writes outside the borrowed fields, code, result, and return storage. The
x86-64 trace includes the stack return read. RV64 uses Sail decoding and
the ordinary Linux instruction-fetch granules.

The linked-image check verifies the actual `peer_bind` edge, its allocated
frame, peer-index and result slots, and the count comparison against
`LIBP2P_PEER_CONNS` that controls secondary admission. Each target receipt
pairs the linked image with the ordinary scenarios and direct vectors covering
empty, mixed, no-match, last-match, and maximum-size all-match tables.
