# QUIC CLOSE event

Queues an asm-quic CLOSE event with the supplied connection handle and code zero.

The [contract](../reference/quic.md#function-libp2p_qclose) takes the initialized
outgoing event ByteList and an aligned eight-byte connection handle. A successful
call appends one 32-byte record and increments the used-byte count by 32. A call
with insufficient room preserves the list and returns status 1.

The [reference](../../lean/Reference/QClose.lean) compares the new extent to
the initialized list capacity. The fixed kind, size and word positions come
from the pinned asm-quic event layout. The [reservation primitive](qevent.md)
writes the common size and kind, returns the record offset, and initializes
the code word to zero. The CLOSE writer fills the handle word at offset 16.

The [direct vectors](../../verification/qclose/vectors.c) compare the complete
allocation and input canaries after each actual call. They cover exact capacity,
truncated capacity, already-populated lists, repeated appends, full queues and
the full u64 connection-handle range through boundary samples.
