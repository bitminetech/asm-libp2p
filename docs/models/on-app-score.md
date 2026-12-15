# Application peer score

Stores the application score for a peer.

## Source

The [handler contract](../reference/scoring.md#function-libp2p_on_app_score) pins the GossipSub P5 definition and the leanp2p score function. The [local reference](https://github.com/bitminetech/asm-libp2p/blob/cfe4e76ac229dd8216b59bdc2aa6cb16bb2c33d0/lean/Reference/OnAppScore.lean) stores the supplied bits at byte 120 of the selected peer. It uses the [peer lookup](peer.md) and the underlying slot lookup.

The [ARM64](../../lean/Models/OnAppScoreARM64.lean), [x86-64](../../lean/Models/OnAppScoreX86_64.lean) and [RISC-V](../../lean/Models/OnAppScoreRISCV64.lean) programs use direct calls. The checker resolves the two relative displacements, checks the event dispatch and compares the handler, Peer and Slot bytes in the linked runner and direct vector executable.

## Assumptions

- The loader preserves the checked executable ranges, local direct branch destinations, and valid return addresses. The target supplies the scalar ISA and ordinary memory profile in the entry conditions.
- State and input have separate, nonwrapping backing storage. The input begins at the peer handle in the event and includes the next eight score bytes. The complete nested stack extent is 128 bytes on ARM64, 168 bytes on x86-64 including the return word, and 96 bytes on RISC-V.
- The public trace may reveal the peer handle, table geometry and selected record header. Peer writes must spare the protected memory. Scalar latency assumptions apply to architectural observations and exclude physical side channels.
- The pinned ISA semantics, Lean kernel, LLVM tools, link maps, symbol resolution, extraction scripts and call encoders are trusted. The dispatcher remains responsible for meeting the entry conditions.
