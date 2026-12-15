# Topic lookup and allocation

## Source

The [pinned allocation rule](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/gossipsub.md#function-libp2p_topic_get) and the [Topic layout](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/gossipsub.md#type-topic) determine selection and initialization. The [Lean reference](../../lean/Reference/TopicGet.lean) uses the [TopicFind reference](../../lean/Reference/TopicFind.lean), including EthLib byte extraction and the pinned FNV-1a digest. It chooses a free slot only after a miss. The direct vectors derive the expected table independently, including unused bytes and canaries, and extend the sixteen-slot cases to the 4096-slot limit.

## Assumptions

The [contract](../reference/gossipsub.md#function-libp2p_topic_get) assigns buffer ownership, extents, alignment, format, use of the public result and timing of invocation to the enclosing caller. The caller supplies a zero-padded template so the leaf can initialize a slot with 55 aligned word copies. A full table returns a successful lookup with a missing index. The four caller adapters reject excessive lengths before packing and translate the missing index to null.

The core proofs assume the loaded bytes, ABI register and return state, baseline ISA features, ordinary memory and stated read, write and execution permissions. RISC-V also requires the registered translation and physical separation conditions. The caller excludes interference for the call. The trace model treats branch choices and access addresses as public and assumes fixed instruction costs under the stated profile. It makes no cache or speculation guarantee.

## Execution and binding

The search is inline. At the handoff, the proof establishes the lookup result, unchanged memory and the preserved registers. A miss rewinds the cursor to the table start. A second bounded loop tests used words before any write. The allocation proof covers both header stores, all key words and the final index store. The two instruction windows share twelve identical bytes on RISC-V. The checked image includes those bytes once.

The [binding checker](../../verification/topic-get/check-linked.py) compares the entire leaf against the exported image, checks the vector branch and verifies the incoming frames, key preparation, hash and allocation destinations and result conversion. The proof covers the leaf. The callers remain responsible for the input conditions and the fate of the enclosing operation. Trusted components include the pinned ISA semantics and decoder profiles, Lean kernel, build toolchain, executable readers and vector harness.
