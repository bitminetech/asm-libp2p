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

In `quic_gather`, the connection handle result is stored into the dial
record before Copy fills its address. Zero reuses the first 24 bytes of
the Copy workspace between the address Copy and the peer-ID Copy. The
workspace starts at stack offset 72 on x86-64, 128 on ARM64, and 144 on
RISC-V. Both Copy calls build their descriptors before use. Later,
StreamAt uses its existing slot at 32, 96, or 112, respectively. The
dial record returned by `qevent` provides Zero's state extent.

In `gossip_peer_up`, the new descriptor starts at stack offset 56 on
x86-64, 112 on ARM64, and 128 on RISC-V. The original 16-byte PeerIdx
and StreamIndex input/result slots remain at 32, 96, and 112,
respectively. The larger frame accommodates the new descriptor and
retains the same lookup operand and result encodings.

## Equivalence and trust

The registered `Baseline.Equal` statements are
[ARM64](../../lean/Requirements/ZeroARM64Equal.lean),
[x86-64](../../lean/Requirements/ZeroX86_64Equal.lean), and
[RISC-V](../../lean/Requirements/ZeroRISCV64Equal.lean). They link the
exact instruction images to the byte reference. The proofs establish
the first return, ABI and memory frames, bounded descriptor and state
accesses, public control and data traces, and finite disjoint peer
schedules. The x86-64 proof includes the return-word read. RISC-V also
accounts for the upper half of the four-byte fetch at the compressed
return and checks ordinary RAM access through the pinned Sail model.

The [reviewed checker](../../verification/zero/check.py) builds the
statement, reference, and image closure from an independent immutable
revision. It verifies that this closure loads no Zero proof provider,
checks all three claims with Lean 4.29.1 and the allowed axioms, and
replays each proof in a fresh kernel. It checks the final linked
runner's symbol and full function image on every target. The
[receipt workflow](../../.github/workflows/zero-equal.yml) runs
145,865 direct ABI vectors on each ISA and the 26 ordinary scenarios on
each of the seven exact linked runners.
