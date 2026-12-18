# Handling a QUIC stream-opened action

## Source

The [pinned handler requirements](https://github.com/bitminetech/asm-libp2p/blob/5c6e90dcc83b0b696cb4ae5f1d029dfea42b24c1/docs/reference/quic.md#function-libp2p_q_opened) and [asm-quic action layout](https://github.com/bitminetech/asm-quic/blob/d12ea4b467050a694ac9125ed1c2a88d9d97b041/include/quic.inc#L125-L137) define the decision and record fields. The [reference](../../lean/Reference/QOpened.lean) distinguishes local opens by their nonzero tag. It checks the generation, pending stream ID, transport flag and connection before binding. A zero transport handle aborts a matching local request. Incoming streams require an open connection and a nonzero transport handle. Allocation effects precede binding or rejection.

## Assumptions

The dispatcher copies the checked 40-byte record into private storage. The [request](../../lean/Requirements/QOpened.lean) describes the tables, stream owner, transport connection, queue and selected child inputs. The caller provides a stable, aligned input and separate, exclusively owned writable state, actions and stack. Each selected call must satisfy its entry conditions, including allocation and queue bounds. The loader provides the linked code, return addresses and ordinary mapped memory.

The [ARM64](../../lean/Models/QOpenedARM64Contract.lean) and [RISC-V](../../lean/Models/QOpenedRISCV64Contract.lean) contracts reserve 1,408 bytes below the incoming stack pointer. [x86-64](../../lean/Models/QOpenedX86_64Contract.lean) reserves 1,440 bytes plus the return word. RISC-V needs multiplication and separate physical backing for protected and writable regions.

The public inputs include layout, addresses, handles, stream and connection metadata, allocator decisions and queue occupancy. The trace covers control flow and memory addresses. The caller observes status, state and action effects and owns the returned stack space. The timing model excludes physical side channels.
