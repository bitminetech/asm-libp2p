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
- [Source provenance and licensing](../../verification/observed/lean/Imports/LEANP2P-PIN.md).
  The adapter uses an unchanged dependency closure from
  `etheorem/leanp2p@f7ea7f1969a086f0ff0e77dc05e269d08cc42043`.
  [The compatibility builder](../../verification/observed/compile_reference.py)
  supplies the Lean 4.29.1 compatibility module during elaboration.
- [ARM64 model](../../lean/Models/ObservedARM64.lean) and
  [ARM64 proof](../../lean/Proofs/ObservedARM64.lean).
  The proof fetches the inspected image through the pinned ARM64 model and
  proves the first return, equality of all 32 result bytes, and the memory
  frame outside those bytes and preservation of registers outside the declared
  clobber list. The [scheduling proof](../../lean/Proofs/ObservedARM64Locality.lean)
  checks disjoint peer byte stores at every instruction boundary. Its entry
  assumptions include executable image bytes, readable inputs, a writable
  output, and a return address outside the function. The public trace theorem
  covers the ordered data access addresses and widths.
- [x86-64 model](../../lean/Models/ObservedX86_64.lean) and
  [x86-64 proof](../../lean/Proofs/ObservedX86_64.lean).
  The model checks the finite instruction decoder against the inspected image.
  The proof fetches each instruction through current memory and proves bounded
  first return through the saved stack word, status, the register frame, all
  32 reference output bytes, and the memory frame outside the output. Its
  entry assumptions include canonical control targets and separation of the
  output from the image and saved return word. The
  [scheduling proof](../../lean/Proofs/ObservedX86_64Locality.lean) preserves the
  first return and reference result under disjoint peer byte stores. The public
  trace theorem covers the ordered data access addresses and widths, including
  the stack read for return.
- [RISC-V model](../../lean/Models/ObservedRISCV64.lean). The model connects the
  linked byte encodings to the pinned Sail decoder. The [fetch and retirement
  bridge](../../lean/Proofs/ObservedRISCV64.lean) binds each site to live memory
  and the Sail instruction handler. The
  [function proof](../../lean/Proofs/ObservedRISCV64Output.lean) proves bounded
  first return and the status, frame and exact 32 bytes. Finite schedules use
  ordinary physical writes outside the fetched and borrowed regions. The
  public trace theorem covers the executed instruction path and ordered
  virtual data accesses, including the direction and byte width of each
  load and store. It obtains their addresses from the actual scalar
  instruction and the base register in the fetched execution state.
- The [linked-image checker](../../tests/verify/observed_linked_image.py) checks
  exact symbol bytes for the seven targets and also compares all 44 x86-64
  instruction forms against the linked runner disassembly.
- The models use the ISA model pins in
  [the model inventory](../../lean/Models/README.md). The audited results use
  `propext`, `Classical.choice`, and `Quot.sound`.

[Direct Linux vectors](../../tests/runner/observed.c) exercise all four
family and transport combinations with canaries and output padding checks.
The [pinned checker](../../tests/verification/check-observed-pinned.py)
builds the approved Lean sources in an isolated verifier checkout, audits the
candidate theorem and exports the reviewed model bytes. The
[receipt workflow](../../.github/workflows/observed-equal.yml) binds those
bytes to the local symbol in each linked runner. The checker trusts
`llvm-objdump`, `llvm-nm`, the platform linker and the Mach-O link map for
artifact extraction. The symbol is a scalar leaf with no veneers or external
call targets in the recorded images. Runtime loading and binding, independent
allocation and lifetime of the aligned caller buffers, and the native stack
or link-register return boundary are caller and platform obligations.

The timing claim is for ordinary scalar integer instructions and the
architectural access/branch profile. It assumes data-independent latency for
the admitted integer forms within this profile. The invocation, its public
arguments, and publication of the canonical result are caller obligations.
