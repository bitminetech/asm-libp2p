# QUIC event reservation

The [QEvent contract](../reference/quic.md#function-libp2p_qevent) reserves aligned
room in the outgoing asm-quic event byte list. The caller supplies the event
kind and size through a two-word input and receives a list-relative offset.
Status 0 reserves the record, writes the common size and kind, and zeroes the
last word. Status 1 leaves the entire list and output word intact.

The [independent reference](../../lean/Reference/QEvent.lean) compares the
request size with the remaining room using natural numbers. It proves that the
three record words lie within the newly reserved span. The allocation contract
permits all seven kinds and sizes at least 24 bytes aligned to eight bytes. The
separate producer predicate records the tighter sizes from the pinned asm-quic
event definitions. The caller supplies the remaining event contents before
publication.

The three ISA proofs cover the fetched instruction and memory-access traces,
the five written words on success, preserved memory and registers, and every
finite schedule of permitted disjoint writes. The public trace depends on the
buffer addresses, size, count and requested size. Event kind and unpublished
contents do not affect it.

The [verifier](../../verification/qevent/check.py) builds the pinned expected
closure before loading the candidate proofs, then audits the axioms and
independently replays the kernel proofs. The [linked checker](../../verification/qevent/check-linked.py)
validates the leaf, direct vector entry, and all seven call sites in `qclose`,
`qreset`, `on_datagram`, `quic_emit` and `quic_gather`.
