# QUIC stream binding

The [internal stream-binding contract](../reference/quic.md#function-libp2p_qstream_bind)
specifies an explicit State pointer and two read-only u64 arguments in memory. The
first argument word holds the full QUIC stream handle. The second identifies an
existing stream record by its State-relative offset. The returned status is zero.

The [independent reference](../../lean/Reference/QStreamBind.lean) uses the
initialized stream table's 368-byte stride and derives the record index from its
offset. It specifies an eight-byte write of the original handle to `S_ID` and a
four-byte write of the index when the handle's low 32 bits select a valid map
entry. The checked arithmetic shows the assembly's shift and modular multiply
recover the same index for every supported table slot.

The three machine proofs cover the public in-range and out-of-range traces,
the return ABI, exact memory effects and arbitrary finite schedules of permitted
peer writes. The [independent verifier](../../verification/qstream-bind/check.py)
compiles the requirements from the expected checkout and replays the candidate
proofs with the kernel. The [linked checker](../../verification/qstream-bind/check-linked.py)
checks the executable bytes, both `libp2p_q_opened` calls and their return to the
common epilogue, and the direct vector entry.
