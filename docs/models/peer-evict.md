# Peer eviction

## Source

- The [function contract](../reference/connections.md#function-libp2p_peer_evict) defines the public scan fields and permitted changes. The [reference](../../lean/Reference/PeerEvict.lean) chooses a minimum and uses the existing [release reference](../../lean/Reference/PeerRelease.lean).
- The [ARM64](../../lean/Models/PeerEvictARM64Contract.lean), [x86-64](../../lean/Models/PeerEvictX86_64Contract.lean) and [RISC-V](../../lean/Models/PeerEvictRISCV64Contract.lean) contracts compose wrapper execution with [peer release](peer-release.md) at the checked call target.
- The [link checker](../../verification/peer-evict/check-linked.py) verifies both function images and their direct call in production and vector artifacts, the vector entry branch, and the peer bind frame, argument setup, call and result use.

## Assumptions

- The caller establishes the input layout, accessible extents, alignment, separation, stack space, return address and exclusive table ownership. No callbacks, concurrent writes to these buffers or outstanding OS accesses are permitted. The checked peer bind sequence leaves the proof of its runtime inputs to the caller.
- The loader preserves the checked code, access permissions and relative placement. The environment supplies the core calling convention and ordinary RAM. RISC-V uses stable user-mode translation, multiplication and compressed instructions with landing pads disabled. The executable region covers each modeled instruction fetch.
- The caller may disclose the addresses, dimensions, state tags, expiries, selected index, invocation time and result. Only those public scan fields determine branches and access addresses. The caller protects unrelated payloads and private stack bytes after return.
- Timing assumes operand-independent latency for the admitted scalar operations on the target CPU. The trace covers architectural instructions and memory addresses. Physical leakage is outside this model.
- Trust includes the pinned ISA semantics, Lean kernel, assembler, linker, symbol and disassembly tools, link maps, byte extraction, model export and comparison scripts.
