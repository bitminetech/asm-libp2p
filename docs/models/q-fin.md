# Receiving a QUIC FIN

## Source

- The [contract](../reference/quic.md#function-libp2p_q_fin) specifies the local mapping and EOF notification. The [reference](../../lean/Reference/QFin.lean) uses the existing QUIC lookup and remote FIN specifications. The [selection proof](../../lean/Proofs/QFinReference.lean) relates lookup to the four instruction-level guards.
- The [ARM64](../../lean/Models/QFinARM64Contract.lean), [x86-64](../../lean/Models/QFinX86_64Contract.lean) and [RV64](../../lean/Models/QFinRISCV64Contract.lean) models record the lookup and conditional notification as consecutive instruction sequences. A successful lookup establishes the entry registers, PC and unchanged memory at the join. The notification code is part of the same leaf and consumes the computed handle in a register.
- The [linked checker](../../verification/q-fin/check-linked.py) checks both sequences as one image, validates the incoming call, argument setup and shared return path, and binds the direct vectors to the same bytes. The dispatcher discards the internal status.
- The vectors cover two slots, reversed mappings, high and low generations, invalid keys and indices, dead slots, stale IDs, duplicate FINs, mirrored FINs, flag combinations and seven remaining capacities. The direct harness compares the full buffers and guards.

## Assumptions

- The caller supplies the initialized state, action queue and input described in the contract. For a matching stream it also supplies readable fields, writable destinations, correct alignment and separation for the inline notification. The lookup proof establishes which slot and handle reach that code.
- The loader provides executable code, a core ABI stack and an executable return address. RV64 requires ordinary RAM, user translation, multiplication and physical separation of writable and protected bytes.
- Public inputs include addresses, stack position, stream ID, table geometry, map selection, slot metadata and action queue dimensions. Unrelated data including payloads and keys may vary independently.
- Timing assumes fixed instruction latency at fixed addresses. Physical side channels are outside the model.
- Trust includes the pinned ISA models, scoped x86 decoder, Lean kernel, toolchain, binary readers and vector harness.
