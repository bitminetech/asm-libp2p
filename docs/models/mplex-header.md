# Mplex header model

The [reference](../../lean/Reference/MplexHeader.lean) constructs two fixed
varint records using EthLib's full-width varint encoder. The reference proves
that copying the used record prefixes produces the key and length bytes, and
that adding the payload gives the unchanged EthLib encoding for every valid
typed frame. The [source pin](../../verification/mplex-header/lean/Imports/MPLEX-PIN.md)
records the revision and source digests.

The wrapper receives two aligned buffers and calls the verified varint writer
twice. The first call uses offsets 0 and 0. The second uses offsets 8 and 24
in the input and output buffers respectively. The wrapper saves the pointers
on its own stack and leaves wire compaction to the caller.

The [ARM64](../../lean/Models/MplexHeaderARM64.lean),
[x86-64](../../lean/Models/MplexHeaderX86_64.lean), and
[RISC-V](../../lean/Models/MplexHeaderRISCV64.lean) models record the resolved
instruction images. The [linked image checker](../../verification/mplex-header/check-linked.py)
checks both direct call destinations, the wrapper bytes, and the previously
verified [varint writer image](varint-put.md) in each final runner. It obtains
symbol addresses and bytes through LLVM tools and uses the linker map for
macOS local symbols.

The [ARM64 instruction lemmas](../../lean/Proofs/MplexHeaderARM64.lean) check
the wrapper's stack and argument operations against the pinned instruction
semantics. They also combine the verified writer's reference, ABI, frame,
termination bound, and effects claims using determinism of retirement.
Full wrapper composition and Section 8 receipts are pending.
