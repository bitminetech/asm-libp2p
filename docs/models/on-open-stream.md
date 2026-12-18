# Opening an application stream

## Source

The [pinned event requirements](https://github.com/bitminetech/asm-libp2p/blob/7ba1a1c687f8be1a70c471161b8676c95462ff5d/docs/reference/streams.md#function-libp2p_on_open_stream) define the ordering and failure reasons. The [Lean reference](../../lean/Reference/OnOpenStream.lean) combines [peer lookup](peer.md), [heap allocation](heap-alloc.md), [copy](copy.md), [stream opening](stream-open.md) and [action reservation](../reference/node.md#function-libp2p_action). The [interface](../reference/streams.md#function-libp2p_on_open_stream) passes all three buffers explicitly.

The machine contracts cover [ARM64](../../lean/Models/OnOpenStreamARM64Contract.lean), [x86-64](../../lean/Models/OnOpenStreamX86_64Contract.lean) and [RISC-V](../../lean/Models/OnOpenStreamRISCV64Contract.lean). Each execution reaches the caller with status zero. The returned memory includes the effects of the selected callees, even when a stream cannot open. The failure record starts at the action buffer's record offset plus the previous used count. Its tag and reason occupy the final two words.

## Assumptions

The dispatcher checks event framing and proposal bounds. The [input snapshots](../../lean/Requirements/OnOpenStream.lean) describe the peer table, its primary connection when present, and the allocator and stream inputs on the paths that use them. The stream request refers to the allocated proposal block. The caller grants exclusive access to state, actions and stack, preserves the input and code, and meets each invoked callee's memory and layout conditions.

The loader supplies the linked code and valid return addresses. Reserve 1,408 bytes below the incoming stack pointer on ARM64 and RISC-V and 1,440 bytes below it on x86-64 plus the incoming return word. RISC-V requires ordinary RAM, independent physical backing for disjoint writable and protected regions, and multiplication support.

The public trace holds addresses, layout, protocol lengths, peer metadata, action capacity and allocation decisions fixed. The first proposal may vary at fixed length. State, status and appended records are visible to the caller, who controls reuse of stack storage. Timing covers instruction paths and memory addresses. Physical side channels are outside the model.

The local paths contain at most 90 ARM64, 93 x86-64 or 91 RISC-V instructions. Add the bounds of the callees actually reached. Lookup takes at most 50 instructions, allocation 2,600 and action reservation 29. For a proposal list of N bytes the copy bounds are 34 + 6N on ARM64, 38 + 8N on x86-64 and 31 + 7N on RISC-V. Stream opening uses the [nested stream bounds](stream-open.md).

The [linked checks](../../verification/on-open-stream/check-linked.py) compare production and vector code and verify the event dispatch edge and five callee sites. The [Lean cases](../../verification/on-open-stream/ReferenceVectors.lean) and [assembly vectors](../../verification/on-open-stream/vectors.c) each cover 12,960 combinations including peer failures, allocation pressure, successful opens and action capacity limits.
