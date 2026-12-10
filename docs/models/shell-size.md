# Shell sizing model

The [function entry](../reference/shell.md#function-libp2p_shell_size)
specifies the public inputs and the observable outcome. The
[Lean reference](../../lean/Reference/ShellSize.lean) computes the natural
number layout from the fixed context allowance, socket counts, 16-byte
poll slot, and eight-byte rounding. Its [arithmetic proof](../../lean/Proofs/ShellSizeReference.lean)
connects these requirements to full-width scalar arithmetic. Valid output
fits in a little-endian u64 and is aligned to eight bytes.

## ARM64 on Linux, macOS and Windows

The [A64 instruction model](../../lean/Models/ShellSizeARM64.lean) uses the
repository's pinned Arm64 decoder and executable-memory semantics. All
three builds use the core A64 ABI with input in x0, output in x1, return
status in x0 and return target in x30. The entry is the direct function
symbol in the linked test executable. It uses zero stack bytes.

The [expected statement](../../lean/Requirements/ShellSizeARM64Equal.lean)
uses the [entry assumptions](../../lean/Requirements/ShellSizeARM64.lean).
The caller provides aligned and accessible buffers, stable input bytes,
exclusive writable output, an aligned stack pointer and an aligned
executable return address outside the procedure. The loader establishes
the executable extent, the ordinary little-endian user-memory profile,
and the recorded instruction bytes at the actual load address. The entry
assumptions model a direct external caller. The leaf has no callee,
OS adapter, dispatch, or pending OS operation.

The [baseline proof](../../lean/Proofs/ShellSizeARM64Equal.lean) executes
at most 23 modeled instructions and proves a fetched return on both
success and invalid input. It preserves the stack and required registers,
memory permissions, and all bytes outside the output. On invalid input it
preserves the entire memory. The [schedule proof](../../lean/Proofs/ShellSizeARM64Concurrency.lean)
allows finite peer writes between instructions, outside code and the
borrowed buffers. Callers establish peer ownership and may share the
read-only parameters.

Public inputs include the parameter words, their addresses, the image
placement and the return address. Previous output and unrelated memory
may be arbitrary. Preparation, invocation timing and use of the result
are caller responsibilities. The timing profile assumes data-independent
scalar ALU latency including MADD and models fetched PCs and accessed
addresses. Memory-system and hardware timing are outside that profile.

The [pinned verifier](../../tests/verification/check-shell-size-pinned.py)
checks the statement and semantic closure against a separate reviewed
checkout, audits allowed axioms, and replays the theorem in a fresh Lean
4.29.1 kernel. The [linked-image checker](../../tests/runner/check_shell_size_linked_images.py)
uses the model export, LLVM tools and a symbol lookup in the actual
ELF, PE, or native Mach-O shell-loop executable. It compares all
instruction bytes and widths and checks overlapping static and loader
relocations. The platform's assembler, linker, loader, extractor and
hardware are trusted for this artifact correspondence. The receipt
identifies the tested executable by SHA-256 and the candidate and reviewed
source revisions by Git commit.

## x86-64 on Linux, macOS and Windows

The [x86-64 instruction model](../../lean/Models/ShellSizeX86_64.lean) uses
the pinned x86lean core semantics with a scoped, prefix-matching decode
table. Linux, macOS and Windows link the same core ABI leaf with arguments
in RDI and RSI and status in RAX. The Windows test runner calls the core
ABI directly. The eight-byte return word is the only stack access.

The [expected statement](../../lean/Requirements/ShellSizeX86_64Equal.lean)
assumes canonical, aligned, nonwrapping buffer and return-word extents.
The loader and caller establish actual page mappings and permissions
outside x86lean's total byte-memory model. The caller protects the input,
output, code, and live return word during execution. The control transfer
target is canonical and outside the leaf. The environment keeps the
recorded instruction bytes executable. The model has no native API calls
or pending OS activity.

The [baseline proof](../../lean/Proofs/ShellSizeX86_64Equal.lean) proves at
most 23 fetched instructions, the exact per-path read/write addresses
including the stack return read, register and memory frame, and the
reference outcome. Peer stores commute at arbitrary instruction
boundaries when they avoid the code, parameter words, return word, and
output. The scalar timing profile assumes data-independent ALU latency,
including integer multiplication, under the same disclosure policy as
ARM64. The width and byte extraction used by the receipt have the same
tool and loader trust assumptions as the ARM64 checks.

## RV64 on Linux

The [RV64 instruction image](../../lean/Models/ShellSizeRISCV64.lean)
contains the linked instructions with their resolved branch displacements.
The examined Linux ABI passes input in a0 and output in a1, returns the
status in a0, and returns through ra. The leaf performs two aligned
64-bit parameter loads and writes a single aligned 64-bit output on
success. It requires zero stack bytes.

The [expected statement](../../lean/Requirements/ShellSizeRISCV64Equal.lean)
requires ordinary Linux user RAM, stable page metadata, aligned and
nonwrapping input and output extents, the mapped image, and an aligned
executable return target outside the leaf. The
[platform boundary](../../lean/Models/ShellSizeRISCV64Call.lean) expresses
stable Sail translation, access and privilege grants. The CPU has the
Zca, M and Zmmul extensions enabled and Zicfilp disabled. The core may
fetch four bytes from an aligned instruction address, so the executable
extent includes the two bytes after the final compressed return. Those
two bytes may have arbitrary values. Physical alias separation protects
the parameters and executable image from the output store.

The [proof](../../lean/Proofs/ShellSizeRISCV64Equal.lean) uses the pinned
Sail model to decode and retire at most 22 instructions, with a unique
first return. It proves the status, exact output bytes, memory and
register preservation, and public instruction-fetch and data-address
traces. The [per-instruction locality proof](../../lean/Proofs/ShellSizeRISCV64Locality.lean)
permits arbitrary finite ordinary RAM writes by peers between
instructions when the writes are physically disjoint from the code,
parameters and output. The scalar timing profile assumes
data-independent latency, including MUL. Memory-system and hardware
timing are outside that profile. The artifact check binds the exported
model bytes and instruction widths to the Linux ELF shell-loop image.
