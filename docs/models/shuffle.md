# Candidate peer shuffle

## Source

The [Gossipsub contract](../reference/gossipsub.md#function-libp2p_shuffle) specifies a Fisher–Yates shuffle over a contiguous range. The [Lean reference](../../lean/Reference/Shuffle.lean) composes exchanges of positions using the [bounded generator](random-below.md) and its EthLib SHA-256 reference. The reference defines the exact order even when peer values coincide. It makes no claim that the distribution is uniform.

## Assumptions

The caller establishes the [ARM64](../../lean/Models/ShuffleARM64Entry.lean), [x86-64](../../lean/Models/ShuffleX86_64Entry.lean) or [RISC-V](../../lean/Models/ShuffleRISCV64Entry.lean) entry conditions. These include a valid return site, ordinary memory, a private stack and three disjoint aligned buffers. The [layout](../../lean/Models/ShuffleGeometry.lean) reserves 262,144 bytes for candidate slots, 16 for the range and 40 for generator state. The range must fit in the list. The caller prevents interference, protects temporary data and manages generator reuse. The loader preserves the checked code placement and direct call targets.

The buffer addresses, code placement, return site, range and status are public. Indexed memory accesses disclose the permutation of positions. The [disclosure proof](../../lean/Proofs/ShuffleDisclosure.lean) shows that this order determines every selected index, including self-exchanges. Peer values, key and counter are private beyond that disclosure. The timing model assumes fixed latency for scalar register operations and includes the data addresses and control paths of the bounded draw. Speculative and physical leakage are outside the model.

## Bounds and call composition

Let k be the count minus one, floored at zero. Each iteration stores the positive remaining count in a private stack word and passes that word to the bounded draw. The returned index lies in the remaining range. Each exchange touches two four-byte cells, which may coincide. The number of remaining cells decreases by one.

| ISA | Wrapper instructions | Own stack in bytes | Total stack in bytes |
|---|---:|---:|---:|
| ARM64 | 14 + 16k | 48 | 608 |
| x86-64 | 11 + 16k | 48 | 688 |
| RISC-V | 14 + 20k | 48 | 656 |

Add k times the [bounded draw cost including its callees](random-below.md#bounds-and-call-composition). The x86-64 totals include return addresses, with 680 bytes below the initial stack pointer. The [linked image checker](../../verification/shuffle/check-linked.py) binds all eight incoming calls, the shuffle body and the nested generator and hash code. Each caller must separately establish the entry conditions.

The [Lean vectors](../../verification/shuffle/ReferenceVectors.lean) and [assembly harness](../../verification/shuffle/vectors.c) cover 102 exact orders for counts from zero through 16. The harness also checks every position for uniqueness and range at full capacity, checks the order checksum and verifies the input, generator state, untouched slots and guard bytes.
