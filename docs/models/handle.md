# Handle packing model

[`libp2p_handle`](../reference/node.md#function-libp2p_handle) packs the selected record's generation into the high 32 bits of a little-endian u64 and its index into the low 32 bits. The independently approved [reference](../../lean/Reference/Handle.lean) defines the index by unsigned subtraction and natural division by the table stride. It follows the State, Table and Handle layout at revision `6df601bdf0c7f828f5c063c034d0fd804861c80e`.

## Entry and callers

| Table | State field for table start | Record stride | Maximum configured count |
|---|---:|---:|---:|
| Connection | 1296 | 1680 | 65,536 |
| Stream | 1312 | 368 | 1,048,576 |
| Peer | 1328 | 184 | 65,535 |
| Pending message | 1424 | 96 | 1,048,576 |

The caller has an existing record and an independently known mapped State extent. The record address is exactly the table start plus the index multiplied by the stride, and the index is within the initialized count. The selected eight-byte header starts on an eight-byte boundary and fits in the mapped extent. The first four bytes hold the generation, which can be any u32. ARM64 and RISC-V read the full header and discard the upper word. x86-64 reads four bytes. The prepared descriptor has the State-relative record offset, the State-relative table start and a public table scale in three aligned little-endian u64 words. The separate eight-byte output is disjoint from the input and State, the leaf code and the return slot.

The [arithmetic proof](../../lean/Proofs/HandleReference.lean) derives the original quotient from a valid selection and proves the multiply-and-extract identity for every index below 2³². For each fixed stride, its product with the corresponding scale is 32 modulo 2³⁷. Consequently bits 5 through 36 of the scaled byte delta give the index. The independent reference does not use the scale.

All 12 original call sites reserve a 32-byte block beyond the original caller locals and saved registers. The first 24 bytes hold the descriptor and the remaining eight bytes receive the handle. The calls pass the explicit State pointer and addresses of these slots and read the handle after the return status. Connection and stream wrappers supply their current record pointer. Gossip, RPC, heartbeat and connection paths supply the retained peer or pending record from their existing table traversal or lookup.

## Execution and trust

The return status is zero. Exactly one output word is written. The leaf preserves State and the ABI frame and makes no subordinate call or OS request. The public trace accounts for 11 ARM64, 12 x86-64 and 14 RISC-V retirements. The public addresses follow from the descriptor geometry, including the read of the selected record header. The generation value does not change the trace. The machine proofs allow finite disjoint ordinary-memory peer writes before, between and after the retirements. The timing proof covers the architectural instruction sequence and address trace, with physical latency, cache and speculation behavior outside that model.

| ISA | Independently checked requirements | Candidate theorem |
|---|---|---|
| ARM64 | [HandleARM64Equal](../../lean/Requirements/HandleARM64Equal.lean) | [ARM64 equal](../../lean/Proofs/HandleARM64Equal.lean) |
| x86-64 | [HandleX86_64Equal](../../lean/Requirements/HandleX86_64Equal.lean) | [x86-64 equal](../../lean/Proofs/HandleX86_64Equal.lean) |
| RISC-V | [HandleRISCV64Equal](../../lean/Requirements/HandleRISCV64Equal.lean) | [RISC-V equal](../../lean/Proofs/HandleRISCV64Equal.lean) |

The models use Lean 4.29.1, ARM64 semantics at `b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`, x86lean at `2a32a6ec0b5ddfe625f3720ac647082830390917`, sail-riscv-lean at `51c635c460125ac87955d061fcd902ce03b8011f`, and Sail at `079463134b9c50450b8393e1566a09fc492a34d9`. ARM64 checks fetch and decode against the actual words. x86-64 uses a scoped decoder compared with independent LLVM disassembly. RISC-V checks mixed-width fetch, Sail decode and compressed expansion, then retires the checked Sail scalar operations with the Linux ordinary user-memory boundary and M and Zca enabled and Zicfilp disabled.

The [independent verifier](../../verification/handle/check.py) checks the expected import closure and strict axioms and replays each theorem in a fresh kernel. The [binary checker](../../tests/verify/handle_linked_image.py) ties the exact images and all 12 direct callers to the seven linked runner hashes. The [workflow](../../.github/workflows/handle-equal.yml) runs each checked runner through the ordinary scenarios. The [Linux vectors](../../tests/runner/handle.c) exercise the four strides, different indices and generations, byte order and unchanged surrounding memory on all three ISAs.
