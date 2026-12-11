# Slot lookup model

[`libp2p_slot`](../reference/node.md#function-libp2p_slot) reads a public 64-bit handle containing an unsigned 32-bit index followed by a 32-bit generation. The caller describes the table with its relative start, count and stride, each an aligned little-endian u64. The lookup writes a positive offset when the index is in range and the record header has the same generation and a nonzero live word. Otherwise it writes eight zero bytes. The returned status is always zero. The [repository reference](../../lean/Reference/Slot.lean) specifies these cases over the full handle and record-header word domains.

## Entry and callers

| Table | Descriptor source in initialized State | Record stride |
|---|---:|---:|
| Connection | 1296 and 1304 | 1680 |
| Stream | 1312 and 1320 | 368 |
| Peer | 1328 and 1336 | 184 |
| Pending message | 1424 and 1432 | 96 |

`libp2p_layout` and `libp2p_init` establish the table locations in an allocation supplied independently by the caller. Calls borrow the initialized state while its extent and descriptor stay valid. The first possible record starts after the 2008-byte fixed header. The [arithmetic proof](../../lean/Proofs/SlotReference.lean) checks all four fixed field pairs and strides. For every index below the count it proves that the eight-byte header is aligned, starts at a positive offset, fits inside the independently granted state extent and does not overflow u64 arithmetic. On entry the mapped extent covers the full table and the separate argument words are accessible. The output is disjoint from the state, descriptor, handle, leaf image and the x86-64 return word.

The four original callers reserve their own descriptor, handle and output slots and pass their aligned addresses directly. Each converts a nonzero offset to a native address after return. The peer caller also keeps its existing connection check. Exact linked checks cover the argument placement, target of each direct call, return handling and each surrounding frame.

| ISA | Caller frame in bytes | Descriptor, handle and output offsets from allocated SP | Leaf stack in bytes |
|---|---:|---|---:|
| ARM64 | 144 | 96, 120, 128 | 0 |
| x86-64 | 144 including return | 32, 56, 64 | 8 including return |
| RISC-V | 160 | 112, 136, 144 | 0 |

## Behavior and observations

| ISA | Index out of range | Generation mismatch | Dead entry | Live match |
|---|---:|---:|---:|---:|
| ARM64 | 9 | 16 | 18 | 19 |
| x86-64 | 8 | 14 | 16 | 17 |
| RISC-V | 9 | 19 | 21 | 22 |

The table counts retired instructions. The instruction and data-address trace depends on public pointer and table geometry, the handle and the selected header. Reading the header is conditional on the public range check. Disjoint finite byte writes by peers can occur before, between or after retirements under the ordinary-memory premises in each statement. They leave the Slot result intact. The leaf preserves nonvolatile state, performs no subordinate calls, allocates nothing and performs no OS operation. The architectural timing proof uses the listed scalar operations and public trace, including the multiply for the public index and stride. Physical instruction latency, speculation and cache policy are platform assumptions.

## Theorems and trust inventory

| ISA | Expected requirements | Checked provider |
|---|---|---|
| ARM64 | [ARM64 statement](../../lean/Requirements/SlotARM64Equal.lean) | [ARM64 equal](../../lean/Proofs/SlotARM64Equal.lean) |
| x86-64 | [x86-64 statement](../../lean/Requirements/SlotX86_64Equal.lean) | [x86-64 equal](../../lean/Proofs/SlotX86_64Equal.lean) |
| RISC-V | [RISC-V statement](../../lean/Requirements/SlotRISCV64Equal.lean) | [RISC-V equal](../../lean/Proofs/SlotRISCV64Equal.lean) |

The repository reference is based on the initialized State, Table and Handle layout at revision `3d646f4b336e41a0690a62754e36bde083c6d643`. The proof uses Lean 4.29.1, the ARM64 semantics at `b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`, x86lean at `2a32a6ec0b5ddfe625f3720ac647082830390917`, sail-riscv-lean at `51c635c460125ac87955d061fcd902ce03b8011f`, and Sail at `079463134b9c50450b8393e1566a09fc492a34d9`. ARM64 checks real fetch and decode for each word. The x86-64 scoped decoder uses an instruction table checked against independent LLVM disassembly of the linked leaf. RISC-V checks mixed-width fetch, Sail decode and compressed expansion, then retires the checked scalar instruction constructors. The RISC-V machine uses Linux user-mode ordinary RAM and contiguous mapped writable output, with M and Zca enabled and Zicfilp disabled.

The [independent verifier](../../verification/slot/check.py) checks the pinned statement's separate import closure, audits dependencies and replays each proof in a fresh Lean kernel. The [linked checker](../../tests/verify/slot_linked_image.py) binds the three leaf images and four caller frames to the SHA-256 of each linked runner. The [workflow](../../.github/workflows/slot-equal.yml) runs all ordinary scenarios on seven targets. The [direct Linux vectors](../../tests/runner/slot.c) cover the four strides, live and stale handles, index bounds, dead records, result endianness and surrounding canaries on all three ISAs.
