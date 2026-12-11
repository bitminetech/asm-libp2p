# `libp2p_copy`

The [buffer ABI and requirements](../reference/node.md#function-libp2p_copy)
define a forward byte copy. [The reference](../../lean/Reference/Copy.lean)
takes a snapshot of the source range in the initial byte memory. [The common
proof](../../lean/Proofs/Copy.lean) shows that increasing byte order and
load-before-store groups produce that snapshot under the overlap rule. It
also covers destination and source bounds, status precedence, rollback on
rejection and bounded payload access.

[The x86-64 model](../../lean/Models/CopyX86_64.lean) decodes the exact linked
bytes through the repository's scoped decoder and pinned x86 semantics.
[The ARM64 model](../../lean/Models/CopyARM64.lean) checks the exact words
against the pinned ARM64 decoder.
[The RISC-V model](../../lean/Models/CopyRISCV64.lean) uses Sail decoding and
compressed instruction expansion for the exact linked bytes.
[The image exporter](../../verification/copy/ExportImage.lean) supplies the
bytes for [the linked runner check](../../verification/copy/check-linked.py).

The three statements register all nine clauses of `Discv5.Baseline.Equal`.
The [ARM64](../../lean/Requirements/CopyARM64Equal.lean),
[x86-64](../../lean/Requirements/CopyX86_64Equal.lean), and
[RISC-V](../../lean/Requirements/CopyRISCV64Equal.lean) requirements give
the entry grants, reference result, and permitted finite disjoint RAM
schedules. The [independent checker](../../verification/copy/check.py)
compares each theorem to its statement from a separate immutable checkout,
checks the permitted axioms, and replays it in a fresh kernel. Hosted receipts
bind the exported bytes and ordinary scenario results to each final runner.

## Caller buffers

Each architecture uses one local copy entry and three inline setup macros.
The direct calls use real alignment and extents from these enclosing
allocations.

| Caller | Source | Destination |
|---|---|---|
| Accepted and dial events | Validated event record or connection slot | Connection slot or allocated action |
| Peer bind and peer down | Connection or peer slot | Peer slot or allocated action |
| Node initialization | Fixed prefix of the validated config | Aligned node state config and private key fields |
| QUIC configuration | Fixed prefix of the validated config | Aligned QUIC configuration record |
| Output and QUIC event compaction | Pending suffix of the connection output or QUIC event buffer | Earlier offsets of that same buffer |

The remaining call sites work with raw subranges. Each inline staging call
uses its own aligned frame space for the job, an 8-byte input buffer and an
8-byte output buffer. It stages exactly the next `min(8, remaining)` bytes.
The private call can succeed for every constructed job because both its
offsets are zero and both extents equal its count. Publication copies just
that many bytes to the final destination. A zero-length raw range performs
no payload access. The caller reserves 160 bytes for this setup, including
the saved working registers. Every copied byte is within the original
caller-authorized slices.

| Caller family | Raw range provenance |
|---|---|
| Node initialization and randomness | Layout table, validated config or protocol span, computed key length, or bounded block remainder |
| Multistream, muxing and streams | Prefix length or frame payload bounded by the protocol, remaining queue, or stream window |
| Noise and key serialization | Fixed key and tag sizes or the authorized contents of a message or protocol record |
| Gossip, inbound gossip and heartbeat | Checked field lengths, live records and allocated event, action or scratch storage |
| QUIC data and queues | Validated datagram, stream or event extent, or the remaining extent during compaction |

## Shared paired-writer linkage

The caller migration changes the distance from the shared Mplex, PBVarint
and PBHead entry to the existing VarintPut writer. Both linked calls still
target the same writer. The earlier approved model images encode the literal
call displacements listed below. A combined replay requires independent
review of a placement-parametric proof and the final relocation checks.

| ISA | Approved call displacements | Copy build call displacements |
|---|---|---|
| x86-64, relative to instruction end | `-0x5f12`, `-0x5f28` | `-0x9a32`, `-0x9a48` |
| ARM64, relative to instruction start | `-0x65cc`, `-0x65dc` | `-0x975c`, `-0x976c` |
| RISC-V, relative to instruction start | `-0x5508`, `-0x5514` | `-0x6ff8`, `-0x7004` |

The affected replay paths are the
[Mplex](../../verification/mplex-header/check-linked.py),
[PBVarint](../../verification/pb-varint/check-linked.py) and
[PBHead](../../verification/pb-head/check-linked.py) final image checks.

The cumulative build uses the reviewed placement-parametric paired-writer
proof. It checks the linked targets and the displacement bounds at both
call sites.

## Cumulative caller frames

The cumulative build appends Copy's 160-byte workspace after the existing
locals. The Handle, PeerAt, TopicAt, StreamAt, and TopicIdx verifiers bind
the revised caller allocations and relative call offsets. Their aligned
argument and result slots and the instructions accessing them retain their
existing offsets and exact bytes.
