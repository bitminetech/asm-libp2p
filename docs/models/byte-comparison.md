# Byte-string comparison

`libp2p_compare(job, left, right, result)` accepts a 48-byte descriptor with
six unsigned 64-bit words. The words hold the left extent, left offset,
right extent, right offset, left length, and right length, in that order.
The four pointers are 8-byte aligned. Each extent describes an independently
accessible read-only span. The spans may overlap. The writable 8-byte result
is separate from the descriptor, both spans, and the call frame.

The function returns status 1 and preserves the result when an offset
exceeds its extent or the length exceeds the remaining extent. It otherwise
stores the equality bit and returns status 0. Different lengths yield zero
without a payload read. Two valid empty strings yield one.

The independent reference uses
[`EthLib.Base.readBytes`](https://github.com/bitminetech/ethlib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Bytes.lean)
at `1db5572e8a2fe0b0404741f619511cb9f2a496ef`. Equal lengths refine the
checked [byte-equality reference](byte-equality.md). The linked direct call
passes the first five descriptor words to that same implementation. The
artifact check verifies both exact function images and the decoded call
target in the final runner.

## Caller-provided spans

| Call site | Left span | Right span |
| --- | --- | --- |
| Multistream message matching | 136 bytes from the enclosing message buffer, with `MS_NEED` as offset. Connection records have 160 bytes available and stream records have 136. | Borrowed protocol string with its exact length, at most 128 bytes. |
| Application protocol lookup | All 136 bytes of the enclosing stream message buffer, with `S_MS_NEED` as offset. The length excludes the trailing newline. | All 128 bytes of the protocol table entry's byte field. |
| Peer lookup, binding and Noise identity check | A fixed 48-byte peer-ID field in an aligned peer, connection or node record. | The connection record's aligned 48-byte remote ID field. |
| Topic lookup | The topic record's aligned 256-byte name field. | Borrowed topic payload with its exact validated length, at most 256 bytes. |
| Gossip cache and promise lookups | The aligned 32-byte ID field of a seen-cache, message-cache or promise record. | Borrowed ID payload with its exact validated length, at most 32 bytes. |
| Validation result | The seen entry's aligned 32-byte ID field. | The pending entry's aligned 32-byte ID field. |

The caller-local macro stages borrowed right slices after checking that the
lengths match and that the copy fits in the reserved stack buffer. Its
copy and wipe each run for exactly the public length. The callers supply
the actual readable length through fixed literals or prior payload
validation. The macro skips the copy for unequal lengths and performs no
payload loads for an empty slice. The descriptor and result are placed
after the caller's existing local slots.

The [verifier](../../verification/byte-comparison/check.py) compiles the
requirements, model, reference, and supporting lemmas from the separately
pinned expected checkout. It checks that none of the three submitted final
theorem providers is present in the expected import closure. It then stages
each submitted theorem source separately and checks its type, declaration
origin, dependency on the corresponding `libp2p_equal` theorem, and transitive
axioms. A fresh kernel replays the checked proof. The [linked image check](
../../verification/byte-comparison/check-linked.py) compares the complete
caller and callee machine images and resolves the direct call on each platform.

In `libp2p_on_validation`, the Pend input/result words start at 32 on x86-64,
96 on ARM64, and 112 on RV64. Pend's result is consumed into a retained record
pointer before Compare runs. Compare's separate 56-byte descriptor/result
region starts at 64, 128, and 144 respectively, within the expanded physical
frames of 136, 192, and 208 bytes. The subsequent PeerAt and TopicAt calls keep
their existing argument and result slots. The linked checkers pin the final
frames and call starts and compare the original setup and result windows.
