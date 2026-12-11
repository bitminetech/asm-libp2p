# Core action room

The model covers `libp2p_room` from entry to the caller’s return address. The function reads the action list’s declared size and used byte count and a separate reserve word. It writes one little-endian room word and returns zero status. [Function contract](../reference/node.md#function-libp2p_room)

## Source

- The requirements at `9e1a7853df6436bea6afc88390363b7c96e96d83` fix the 24-byte output header and the action reserve. The reference subtracts the header, used bytes and reserve as unbounded natural numbers. Its boundary vectors check the full 64-bit fields, including sums that exceed 64 bits. [ByteList layout](../reference/node.md#type-bytelist) · [Reference](../../lean/Reference/Room.lean) · [Reference properties](../../lean/Proofs/RoomReference.lean)
- The ISA models use the repository’s pinned semantics. The reviewed requirements instantiate the shared equal statement for each emitted image. [Shared model pins](peer-at.md) · [Baseline](../../lean/Proofs/Baseline.lean)

| ISA | Retired instructions | Model, requirements and theorem |
|---|---:|---|
| ARM64 | 12 | [Model](../../lean/Models/RoomARM64.lean), [requirements](../../lean/Requirements/RoomARM64Equal.lean), [equal](../../lean/Proofs/RoomARM64Equal.lean) |
| x86-64 | 11 | [Model](../../lean/Models/RoomX86_64.lean), [requirements](../../lean/Requirements/RoomX86_64Equal.lean), [equal](../../lean/Proofs/RoomX86_64Equal.lean) |
| RV64 | 16 | [Model](../../lean/Models/RoomRISCV64.lean), [requirements](../../lean/Requirements/RoomRISCV64Equal.lean), [equal](../../lean/Proofs/RoomRISCV64Equal.lean) |

## Assumptions

- The caller and loader establish the fixed readable header and reserve, the writable result, the executable entry and return targets, and the ordinary stack mapping. Declared size does not supply a memory extent. The function reads no payload. The x86-64 user-memory model assumes the mapped permissions for its canonical spans. RV64 uses ordinary user RAM with the pinned compressed scalar profile.
- Concurrent ordinary peer writes can occur in any finite schedule at instruction boundaries when they are disjoint from protected regions. Those regions include code fetch granules, both input borrows, the output and the return frame. The proof preserves the peer writes and the specified result.
- The architectural timing model assumes data-independent latency for the scalar operations used. It models executed instructions and data addresses. Caches, speculative execution and physical latency are outside the model. The only disclosed value is the room word.
- The exact-artifact check trusts the linked symbol extraction, instruction decoding and loader mapping. It checks all reachable leaf bytes, the five original resolved call edges, the caller stack allocations and the setup and result bytes. [Linked checker](../../tests/verify/room_linked_image.py)

The independent verifier compiles the expected statement and its semantic imports separately, checks the allowed axioms and uses a fresh kernel. The hosted workflow binds these checks to the exact linked runner and checks the direct sizing vectors on each target. [Verifier](../../verification/room/check.py) · [Vectors](../../tests/runner/room.c) · [Target receipts](../../.github/workflows/room-equal.yml)
