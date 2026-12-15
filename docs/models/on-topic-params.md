# Setting topic parameters

## Source

The [pinned event rule](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/scoring.md#function-libp2p_on_topic_params), [parameter layout](../reference/scoring.md#type-topicparams) and [topic table](../reference/gossipsub.md#type-topic) specify the update. The [reference](../../lean/Reference/OnTopicParams.lean) reuses TopicFind, with its EthLib byte extraction and FNV-1a digest. It replaces the parameters in the first matching slot or initializes the first free slot on a miss. It sets the parameters bit while preserving other flags on a hit. When there is no available slot, the result is the missing index and the table is unchanged.

## Assumptions

The [contract](../reference/scoring.md#function-libp2p_on_topic_params) requires exclusive state and output buffers and an immutable packed template. The dispatcher stages the name, length, digest and seventeen parameter words in the step scratch buffer. It uses a separate eight-byte cell for the index. The caller establishes the event size, validates the name length and owns the scratch for the duration of the call.

The core proofs assume the loaded bytes, ABI register and return state, baseline ISA features, ordinary memory and stated read, write and execution permissions. RISC-V also requires the registered translation and physical separation conditions. The caller excludes interference for the call. The trace model treats branch choices and access addresses as public and assumes fixed instruction costs under the stated profile. It makes no cache or speculation guarantee.

## Execution and binding

The inline search proves the slot address and index together. A hit reads and updates the flags and enters the copy loop at word 38. A miss rewinds the cursor and searches for a free slot before writing the two header words and the entire template. The loop ends at word 55 in both cases. The RISC-V instruction windows share twelve bytes, checked for equality and included once in the exported image.

The [binding checker](../../verification/on-topic-params/check-linked.py) compares the complete leaf and direct test entry with the exported bytes. It also checks the dispatcher guard, staging code, hash call, argument registers, destination and return path. The theorem covers the leaf. The dispatcher remains responsible for its input conditions. The vectors compare the full state with an independent expected result and check the input and output boundaries. Trusted components include the pinned ISA semantics and decoder profiles, Lean kernel, build toolchain, executable readers and vector harness.
