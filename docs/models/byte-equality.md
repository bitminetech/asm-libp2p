# `libp2p_equal`

The [buffer ABI](../reference/node.md#function-libp2p_equal) defines a
40-byte job, two aligned read-only spans, and one aligned eight-byte result.
The [reference adapter](../../lean/Reference/ByteEquality.lean) uses
`EthLib.Base.readBytes` from the immutable EthLib revision
`1db5572e8a2fe0b0404741f619511cb9f2a496ef`. It compares the fixed-length
vectors extensionally. The [common proof](../../lean/Proofs/ByteEquality.lean)
shows that the OR of the byte XORs is zero exactly when the two vectors
are equal. It also relates the implementation's unsigned subtraction
checks to the reference's subrange bounds.

## Caller buffers

- Stream proposal matching passes the aligned beginning of the stream's
  136-byte message buffer and the cursor in the job. The complete proposal
  is already present in the stream buffer. Its newline is excluded from
  the compare, as before. The second span is the fixed 128-byte protocol
  field in an aligned 136-byte proposal table entry.
- Gossipsub's don't-want lookup compares the ring entry's fixed 32-byte
  ID field against an ID in a cache entry, validated publish event, or
  pending message. Each of these layouts supplies an aligned 32-byte ID
  field. The checked message length controls the selected bytes and
  does not establish the field's accessible extent.

Both callers reserve 48 bytes of private stack for the job and result.
They read the result after a successful status. The aligned enclosing
stream buffer supplies its own true extent even when its selected suffix
begins at an unaligned address.

## Trace and disclosure requirements

The descriptor, entry and return geometry, and access permissions are
public. Compared bytes are secret. Bounds checks use descriptor fields.
The loop reads one byte from each input per iteration, performs XOR
and OR, and decides whether to iterate using the remaining public
count. A successful call writes only the equality bit in a full u64.
A rejected job leaves the output untouched. The comparison temporaries
are cleared before the callee returns. The machine claim concerns
retired instructions and modeled addresses in the ordinary user-memory
profile.

The [ARM64](../../lean/Requirements/ByteEqualityARM64Equal.lean),
[x86-64](../../lean/Requirements/ByteEqualityX86_64Equal.lean), and
[RISC-V](../../lean/Requirements/ByteEqualityRISCV64Equal.lean) requirements
register the byte image and the nine equality obligations. The x86-64
proof treats the architectural auxiliary flag as an undefined public
oracle choice. The RISC-V proof covers the four-byte instruction fetch at
the final compressed return, including mapped padding past the symbol.

The [independent checker](../../verification/byte-equality/check.py)
rebuilds the pinned reference and requirements before admitting candidate
proofs, checks the allowed axioms, and replays the proof terms in a fresh
kernel. The [linked image check](../../verification/byte-equality/check-linked.py)
compares the exported bytes to the function address in each runner.
The [direct vectors](../../verification/byte-equality/vectors.c) exercise
the descriptor ABI, every mismatch position in the tested ranges, empty
and overlapping inputs, invalid unsigned bounds, and output sentinels.
