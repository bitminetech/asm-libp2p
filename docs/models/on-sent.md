# Sent-byte accounting

## Source

The [function contract](../reference/connections.md#function-libp2p_on_sent) specifies the state update and statuses. The [reference](../../lean/Reference/OnSent.lean) applies [connection lookup](conn.md) to the event handle at offset 16. A hit selects the in-flight word at connection offset 144. Natural-number subtraction clamps the result at zero for any unsigned count at event offset 24.

## Assumptions

The caller supplies the initialized buffers, independent state extent, disjoint stack, stable code mapping and valid return address required by the contract. The [ISA models](peer-at.md) assume ordinary memory and stable address translations. RISC-V uses the compressed instructions in the connection lookup profile. The loader preserves the reviewed relative placements of the handler, connection lookup and slot lookup. Concurrent writes are limited to addresses allowed by each instruction's peer conditions.

The trace exposes addresses, table geometry, the handle and slot headers. RISC-V also treats the reported byte count and in-flight counts as public because it branches to clamp the subtraction. The x86-64 and ARM64 handlers use conditional moves or selects. Each ISA's timing claim counts the wrapper instructions and nested lookup trace for that path.

## Verification

The [verifier](../../verification/on-sent/check.py) checks the pinned imports, registered statements, callee use, allowed axioms and fresh kernel replay. The [image exporter](../../verification/on-sent/ExportImage.lean) produces the three function bodies per ISA. The [linked check](../../verification/on-sent/check-linked.py) checks these bytes, both nested calls, the SENT dispatch and continuation, and the direct vector image. The trust boundary includes the assembler, linker, LLVM symbol reader and disassembler, Mach-O link map, Python comparison code and the platform loader.

The [Lean vectors](../../verification/on-sent/ReferenceVectors.lean) and [direct tests](../../verification/on-sent/vectors.c) cover inactive and stale slots, valid hits, boundary counts, saturation and state preservation.
