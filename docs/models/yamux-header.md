# Yamux header models

The models verify that the Yamux header helper encodes its four input words into the 12-byte header specified by pinned EthLib.

## Source

The shared baseline uses the pinned ARM64, Sail RISC-V and x86lean ISA models
registered in [the Lean model inventory](../../lean/Models/README.md).
The reference [word adapter](../../lean/Reference/YamuxHeader.lean) uses the
exact vendored Yamux and ByteOrder sources from EthLib revision
`24f2ccdaeb9fb79a4af73c794f856c17c84a16db`. Both files are checked against
their pinned source and SHA-256.

The registered theorems are `Libp2p.YamuxHeader.ARM64.equal`,
`Libp2p.YamuxHeader.RISCV64.equal`, and
`Libp2p.YamuxHeader.X86_64.equal`.

## Assumptions

The caller establishes the core argument and stack alignment, valid extents,
borrowed buffer lifetime, disjoint writable output and return continuation.
The core reads four 8-byte input words and writes a fixed 12-byte destination.
The peer-step model permits ordinary byte writes to memory disjoint from the
call's code and data. The caller owns scheduling, grants and confidentiality
outside the core boundary.

The loader installs exactly the linked image and gives it execute permission.
Linux ELF uses its linked mapping. Windows PE and macOS Mach-O permit a
uniform image slide that preserves the helper and each caller's relative
placement. The permitted load map keeps the addresses representable, aligned
and canonical where required. It leaves the checked instructions and relative
calls intact, with no interposition, veneers, text patches or user-mode
modification. Each verified runner contains seven direct calls to the local
symbol and no reachable callee within the helper other than the return to
its caller.

The RISC-V boundary assumes Linux user mode, stable ordinary RAM translation
with no MMIO, and the listed CPU feature profile. It accounts for the full
fetch granules and checks executable, load and byte-store grants at their
actual physical backing. The x86lean memory is total, so the x86-64 entry
assumptions supply external mapping and permissions.

Lean's kernel, the pinned ISA models, the C and assembly toolchains, LLVM's
symbol, relocation and disassembly tools, the build and loading environment,
and the implementation of each pinned instruction are in the trust boundary.
For x86-64 the verifier checks LLVM's disassembly opcode, width and operands
against a canonical rendering of the independently pinned x86lean AST. The
ARM64 and RISC-V decoders are checked in Lean.

## Linked verification

The `equal-yamux-header` CI job checks the exact requirements, reference and
imported proof dependency closure from `LIBP2P_EXPECTED_COMMIT`, recompiles
the candidate theorem in isolation, audits its axioms and replays it in a
fresh kernel. The independent model export gives instruction bytes and
boundaries, plus the decoded x86-64 operand representation.

The same job checks each final runner against that export. The seven
target-specific receipts record the runner hash, the helper's linked
interval, every direct call and its continuation, the proof ID, and the
candidate and expected revisions. The macOS receipts use runners linked
with the native macOS SDK and the native link map.

CI generates a proof tick for an ISA after the strict kernel check and every supported
OS receipt pass for the selected revisions and the same linked runners.
