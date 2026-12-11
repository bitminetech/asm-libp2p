# Heartbeat list outbound lookup

`libp2p_list_outbound` reads the outbound flag of the selected peer in the
heartbeat candidate list. Its specification is the repository layout at
`5101e9fe51b07d4fb7995ad6cc3147d61a796714`, in
[include/state.inc](../../include/state.inc) and
[the heartbeat implementation](../../asm/core/arm64/heartbeat.s).
The independent [reference](../../lean/Reference/ListOutbound.lean) selects
one peer by list index and returns the peer's flag bit zero.

| Argument | Role | Representation |
| --- | --- | --- |
| List | Input | Aligned heartbeat `SC_LIST` part with packed little-endian u32 peer indices |
| Index | Input | Aligned eight-byte little-endian list index |
| State | Input | Aligned portable node state including its peer table |
| Result | Output | Aligned eight-byte little-endian Boolean, zero or one |

The caller borrows the list part of scratch and the state without transferring
ownership. The list has at most 65,536 entries and the actual initialized count
is no greater than the number of peer slots. The state table has aligned offset
at byte 1328, at most 65,535 slots and 184 bytes per slot. Byte 72 of each slot
starts its eight-byte flags word. The accessible list and state extents are
established by the caller's actual storage and table layout. The index is
strictly below the initialized list count and its selected peer number is
strictly below the peer table count. These preconditions make the offsets
nonwrapping and naturally aligned. The result is disjoint from the other
arguments, code and callee stack. After storing the result the function returns
status zero.

The only original caller is `libp2p_keep_outbound`. Its source,
`libp2p_mesh_maintain`, passes `SC_LIST` and the count returned by
`libp2p_candidates`. The candidate scan appends the currently visited peer
index at most once per peer, within the allocated scratch part. Sorting,
shuffling and the kept-list exchanges preserve the initialized range and the
valid peer indices. The three lookup sites use an index bounded respectively
by the kept count, by the original count, and by the guarded decrement of the
kept count. The caller uses two separate aligned local words for the borrowed
index and result, and reads the result after return.
