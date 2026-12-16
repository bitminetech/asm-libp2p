# Connection allocation

The [reference](../../lean/Reference/ConnNew.lean) follows the [pinned connection rule](https://github.com/bitminetech/asm-libp2p/blob/58583f13d5493b2347d0346ad5d6b54a5aa2876e/docs/reference/connections.md#function-libp2p_conn_new). The [buffer interface](../reference/connections.md#function-libp2p_conn_new) takes the current time explicitly. Callers translate the transport choice to the stored QUIC flag before the call.

## Assumptions and bounds

The [requirements](../../lean/Requirements/ConnNew.lean) place 1,680-byte slots after the fixed state fields and before the heap. The slot allocator installs the DIALING phase and increments the generation. TCP heap failure clears the phase while retaining that generation. The proofs track the exact ordered writes, including private stack words. They require the allocator entry conditions at each actual call, disjoint buffers and executable return addresses. The RISC-V proof uses nonaliasing ordinary RAM.

All paths take at most 3,932 instructions plus eleven per table entry, including both allocators. The public trace depends on the buffer addresses, stack, code base, vacancy layout, selected slot, transport and heap metadata. The timestamp, handshake timeout, live count and outbound bit can vary independently.

## Checks

The [linked-image check](../../verification/conn-new/check-linked.py) checks the production and vector entry bytes, both allocator destinations and images, and the three caller frames, request stores and result handling. The [Lean vectors](../../verification/conn-new/ReferenceVectors.lean) compare ordered writes with an independent allocation calculation. The [assembly vectors](../../verification/conn-new/vectors.c) compare the complete state and guarded buffers for the same 360 cases. They cover all slot positions, full and empty tables, both transports and directions, generation and deadline rollover, exhaustion, exact allocation, free-list links and splitting.
