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

The [ARM64 proof](../../lean/Proofs/MplexHeaderARM64.lean) checks the wrapper's
stack and argument operations against the pinned semantics. Its serial
composition proves the two writer entries and retirements, preservation of
the first record across the second call, restoration of the return state,
and the zero return status. The [x86-64 instruction lemmas](../../lean/Proofs/MplexHeaderX86_64.lean)
check the direct call and stack operations. The [RISC-V fetch proof](../../lean/Proofs/MplexHeaderRISCV64Fetch.lean)
binds the linked bytes and the ordinary RAM grants to the pinned Sail fetch,
decoder and instruction retirement. Each ISA proof reuses the verified
writer theorem.

Full wrapper trace and concurrency proofs and Section 8 receipts are pending.
