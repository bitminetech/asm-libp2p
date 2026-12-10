# Protobuf length-delimited field size models

## Source

The [reference](../../lean/Reference/PBSize.lean) uses the unchanged EthLib
`Encoding.Protobuf.encodeKey` and `Encoding.Varint.encode` at
`1db5572e8a2fe0b0404741f619511cb9f2a496ef`. The mathematical value is the
byte count of the encoded key (wire type 2), the encoded payload length, and the
payload. The reference reports overflow when this sum exceeds the u64 range.
The same count equals the length of `encodeRecord` when the payload length
fits the argument word.

The [scalar arithmetic proof](../../lean/Proofs/PBSize.lean) relates the exact
wire key to the old scalar helper's key calculation. Adding the wire bits
changes neither the first 128 threshold nor any higher seven-bit group. The
compatibility adapter preserves that helper's modular result. Near the end
of the u64 range its call uses a length reduced by 128. Both lengths have ten
encoded bytes, so the caller can restore the original modular total after the
checked call. The scalar adapter is private to the assembled Identify and
GossipSub paths.

- [ARM64 instruction model](../../lean/Models/PBSizeARM64.lean) and
  [fetched replay](../../lean/Proofs/PBSizeARM64.lean)
- [x86-64 instruction model](../../lean/Models/PBSizeX86_64.lean) and
  [fetched replay](../../lean/Proofs/PBSizeX86_64.lean)
- [RISC-V instruction model](../../lean/Models/PBSizeRISCV64.lean) and
  [Sail decoding](../../lean/Proofs/PBSizeRISCV64Decode.lean) and
  [Linux RAM fetch](../../lean/Proofs/PBSizeRISCV64Fetch.lean)

## Assumptions

The caller supplies two aligned readable eight-byte input words and one aligned,
exclusive writable eight-byte word. The inputs hold public field and payload
length values. They may share storage with each other. The output does not
overlap the inputs, executable code or the caller's return slot. The caller owns
the output through the last access. Concurrent readers may share the input
words, and writers may use disjoint memory. All storage is ordinary user memory.
The leaf owns no external resources and makes no calls.

ARM64 fetches fixed four-byte words through its pinned model. The x86-64
model recognizes the leaf's exact encodings and the artifact checker compares
the instruction boundaries and decoded operands with LLVM. RISC-V uses the
pinned Sail decoder with compressed instructions enabled and landing pads
disabled. Its fetch proof uses ordinary mapped RAM with stable mappings and
permissions, including the possible four-byte fetch at the compressed return.
The assembler, linker, loader, LLVM byte and symbol extraction, pinned ISA
semantics, Lean kernel, and ordinary-memory execution profiles are trusted
at these boundaries.

## Artifact checks

The [linked checker](../../tests/verify/pb_size_linked_image.py) compares the
instruction image and checks the private adapter's call and all 21 linked calls
into that adapter. It resolves Mach-O symbols through the native link map and
ELF and PE symbols through LLVM. The
[direct vectors](../../tests/runner/pb-size.c) exercise varint thresholds,
aliased inputs, and checked overflow with output canaries.


The [independent verifier](../../verification/pb-size/check.py) loads the
requirements and exports all three images from a separately pinned checkout.
It checks that the reviewed import closure has no submitted PBSize proof
modules, audits the three equal theorems, and replays each in a fresh kernel.
