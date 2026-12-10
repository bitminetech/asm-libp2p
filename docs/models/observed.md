# Observed address model

`libp2p_observed` takes an aligned 32-byte public address record, an aligned
8-byte public transport selector, and an aligned 32-byte output buffer. The
buffers are disjoint. The output is the little-endian length, the canonical
binary multiaddr, and zero padding to the end of the buffer. See the [ABI and
wire format](../reference/identify.md#function-libp2p_observed).

## Reference and trust inventory

- [Reference adapter](../../lean/Reference/Observed.lean).
  `Libp2p.Observed.wire_eq_toBytes` equates the ABI field encoding to
  `Multiformats.Multiaddr.toBytes` for IPv4 and IPv6 over TCP and QUIC v1.
- [Source provenance and licensing](../../verification/observed/LEANP2P-PIN.md).
  The adapter uses an unchanged dependency closure from
  `etheorem/leanp2p@f7ea7f1969a086f0ff0e77dc05e269d08cc42043`.
  [The compatibility builder](../../verification/observed/compile_reference.py)
  supplies the Lean 4.29.1 compatibility module during elaboration.
- [ARM64 model](../../lean/Models/ObservedARM64.lean) and
  [ARM64 proof](../../lean/Proofs/ObservedARM64.lean).
  The proof fetches the inspected image through the pinned ARM64 model and
  proves the first return, equality of all 32 result bytes, and the memory
  frame outside those bytes and preservation of registers outside the declared
  clobber list. Its entry
  assumptions include executable image bytes, readable inputs, a writable
  output, and a return address outside the function.
- [x86-64 model](../../lean/Models/ObservedX86_64.lean) and
  [x86-64 proof](../../lean/Proofs/ObservedX86_64.lean).
  The model checks the finite instruction decoder against the inspected image.
  The proof fetches each instruction through current memory and proves bounded
  first return through the saved stack word, status, the register frame, all
  32 reference output bytes, and the memory frame outside the output. Its
  entry assumptions include canonical control targets and separation of the
  output from the image and saved return word.
- [RISC-V model](../../lean/Models/ObservedRISCV64.lean). The model connects the
  linked byte encodings to the pinned Sail decoder. The [fetch and retirement
  bridge](../../lean/Proofs/ObservedRISCV64.lean) binds each site to live memory
  and the Sail instruction handler. Function-level RISC-V execution refinement
  is pending.
- The [linked-image checker](../../tests/verify/observed_linked_image.py) checks
  exact symbol bytes for the seven targets and also compares all 44 x86-64
  instruction forms against the linked runner disassembly.
- The models use the ISA model pins in
  [the model inventory](../../lean/Models/README.md). The audited results use
  `propext`, `Classical.choice`, and `Quot.sound`.

[Direct Linux vectors](../../tests/runner/observed.c) exercise all four
family and transport combinations with canaries and output padding checks.
Section 8 receipts remain pending.
