# QUIC stream lookup

The [stream lookup contract](../reference/quic.md#function-libp2p_qstream_of) takes
State, an aligned u64 handle input, and an aligned u64 output. The status is zero
on return. The output is zero for an absent stream or a nonzero, State-relative
record offset for a match.

The [independent reference](../../lean/Reference/QStreamOf.lean) bounds the
low-32-bit key by the initialized stream count before reading the u32 map entry.
It checks the same bound on that entry before addressing the record at the
368-byte stride. A match requires a nonzero `S_USED` and an exact u64
`S_ID` comparison. The bounds establish that the observed reads stay within
State and that a valid record offset cannot equal the absent sentinel.

The three proofs cover the fetched instruction and memory-access traces,
preserved registers and memory, and every finite schedule of permitted
disjoint writes. The [independent verifier](../../verification/qstream-of/check.py)
compiles the expected closure before admitting the candidate proof modules.
The [linked checker](../../verification/qstream-of/check-linked.py) validates the
input, status, output and control flow in the four production callers
`q_data`, `q_fin`, `q_reset` and `q_acked`, together with the direct vector
entry and complete leaf image.
