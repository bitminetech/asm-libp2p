# `libp2p_zero`

The [zero buffer ABI](../reference/node.md#function-libp2p_zero) specifies
the writable state extent and selected subrange. The independent
[byte reference](../../lean/Reference/Zero.lean) gives the status and
result for every job. The [common proof](../../lean/Proofs/Zero.lean) relates
the subtraction-based machine check to the reference and proves that
forward word stores and the byte tail implement the selected range.

## Caller buffers

The core passes each job in an aligned private stack slot. Callers with a
Copy workspace reuse its first 24 bytes after the preceding Copy call
returns. The other four caller families reserve 32 bytes in their frames.
The existing callers do not consume Zero's old end pointer. The callers
that formerly returned the same register have no result of their own.

| Caller family | Independently accessible state span |
|---|---|
| Node initialization | Node allocation extent read from the size word after the layout bounds check. Zero starts after the size word and stops before the heap. |
| Slot allocation | The aligned fixed-stride record selected within its allocated table. The generation and in-use words are outside the requested span. |
| Action construction | The aligned record at the used end of the action list, after checking that the requested record fits the remaining list capacity. |
| Noise split | The connection slot selected by the owning call. The cleared field is the 32-byte ephemeral private key. |
| Peer release | The peer's row in the allocated peer-by-topic table, with the configured number of fixed-size topic entries. |
| Gossip peer up | The peer's assigned ring of fixed-size don't-want entries, sized from the validated configuration. |
| Topic, seen and message-cache insertion | One fixed-stride or layout-sized entry at an allocated table index. |
| QUIC configuration and dial | A fixed-size configuration block or a size-checked dial record. The peer-ID subrange is within the dial record. |
| DER integer decode | One of the two 32-byte scalar slots in the aligned 64-byte signature scratch region. |

The allocated record, table, and scratch layouts establish alignment and
the writable extents independently of the Zero job. Each borrow ends on
return. An empty valid subrange performs no state access.
