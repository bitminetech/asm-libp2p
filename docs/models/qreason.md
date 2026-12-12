# QUIC dial-failure reason

The leaf reads the 64-bit reason field at byte 32 of an `asm-quic`
`DIAL_FAILED` action. The independent reference uses the enum definitions in
`asm-quic/include/quic.inc` at revision
`d12ea4b467050a694ac9125ed1c2a88d9d97b041` and the translation documented in
`docs/reference/quic.md` and `include/libp2p.inc` at asm-libp2p revision
`b7a36c13643edab025a27e811028b4d0aa060c04`.

| QUIC reason | libp2p reason |
|---|---|
| `HANDSHAKE_TIMEOUT` (4) | `CONNECT` (1) |
| `PEER_ID` (6) | `PEER_ID` (3) |
| `LIMIT` (8) | `LIMIT` (4) |
| Every other 64-bit word | `HANDSHAKE` (2) |

The caller places the QUIC reason and libp2p output in adjacent, separately
aligned eight-byte slots in its existing frame. It reads the output slot
after the leaf returns and passes that word to `libp2p_conn_teardown`.
The leaf returns status zero and has a fixed instruction sequence on every
ISA. The actual trace contains the aligned input read, output write and
x86-64 return-stack read. The RV64 trace records the fetch granules and
covers both halfword alignments of the code.

The [independent reference](../../lean/Reference/QReason.lean) proves that
the ISA-specific select and arithmetic expressions match the enum table
for every 64-bit word. The [isolated verifier](../../verification/qreason/check.py)
replays the three theorems with the pinned models in a provider-free
checkout. The [linked-image checker](../../verification/qreason/check-linked.py)
verifies the leaf bytes, sole dial-failure call edge, frame slots and teardown
consumer. The workflow records the candidate and expected revisions,
the ordinary runner and direct-vector hashes, and the per-target results.
