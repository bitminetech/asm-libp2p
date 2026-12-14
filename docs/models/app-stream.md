# Application stream lookup

## Source

The [contract](../reference/streams.md#function-libp2p_app_stream) pins the original application visibility rule and stream layout. The [reference](../../lean/Reference/AppStream.lean) uses [Stream](stream.md) to reject invalid handles. A live entry must have kind 3 and bit 7 set in its flags. The function writes the state-relative byte offset or zero to a separate little-endian word, and returns status zero.

## Assumptions

The external caller supplies initialized State with an independently known extent, one aligned handle word, one aligned writable result word and the private stack described by the contract. The caller establishes separation, controls ownership for the full duration of the call, and supplies valid return and code addresses. The platform supplies the [pinned ISA models](peer-at.md), ordinary RAM, executable code, stable translations and no dynamic rebinding. RISC-V uses the Stream user-mode profile with Zca enabled and Zicfilp disabled. The loader must preserve the checked mapping of all three functions.

Trace inputs include addresses, the handle and the aligned public table words read by the lookup. The model checks retirement counts and architectural addresses. Concurrent writers may access disjoint memory under the per-ISA entry and peer conditions. Caller byte checks establish the event handlers’ argument handoff. Each handler remains responsible for its own entry conditions.

## Verification

The [pinned verifier](../../verification/app-stream/check.py) checks expected imports, theorem types, callee dependencies, allowed axioms and fresh kernel replay. The [exporter](../../verification/app-stream/ExportImage.lean) reads the fixed requirement images. The [linked checker](../../verification/app-stream/check-linked.py) checks both direct-call relocations, the nested images, the [caller instructions](../../verification/app-stream/callers.json) and the direct test entry. The trust boundary includes the assembler, linker, object readers, disassembler, Python relocation and comparison code, and Mach-O link map. The [reference vectors](../../verification/app-stream/ReferenceVectors.lean) and [direct tests](../../verification/app-stream/vectors.c) cover 10,757 cases, including the last index of the largest supported table.
