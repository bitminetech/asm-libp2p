# Output prefix removal

## Source

The [function contract](../reference/muxers.md#function-libp2p_out_drop) specifies the two buffer pointers, rejection rules and output layout. The [reference](../../lean/Reference/OutDrop.lean) selects the original bytes beginning at the requested count. The sequence theorem identifies the result with dropping that prefix. The proof includes unchanged bytes from the new end through byte 767.

## Assumptions

The caller supplies aligned, nonwrapping buffers, private stack space, a valid return address, ordinary RAM and stable executable mappings. The [machine models](peer-at.md) provide the ISA semantics. The linked wrapper and copy routine retain their reviewed relative positions. The RISC-V model checks the physical backing of the buffers and stack as well as the virtual addresses. Peer writes may interleave at each instruction when they respect the disjointness conditions.

The trace exposes addresses, input length and drop count. The payload bytes remain private. For a retained length of `n` bytes (zero for rejection), the instruction bounds including the nested call are `65 + 8n` on x86-64, `59 + 6n` on ARM64 and `59 + 7n` on RISC-V.

## Verification

The [checker](../../verification/out-drop/check.py) audits the independent imports, checks the expected statements and copy dependencies, audits axioms and replays the proofs. The [exporter](../../verification/out-drop/ExportImage.lean) emits the wrapper and callee images. The [linked checker](../../verification/out-drop/check-linked.py) compares both images in the runner and vector binary and checks the two drain call sites, arguments and return edges. The trust boundary includes the assembler, linker, LLVM tools, Mach-O link map, comparison code and platform loader.

The [Lean cases](../../verification/out-drop/ReferenceVectors.lean) and [assembly tests](../../verification/out-drop/vectors.c) cover every valid length and count, excessive drops, oversized lengths and maximum unsigned values. The assembly tests compare the complete output and surrounding guards against a snapshot moved with `memmove`.
