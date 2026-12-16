# Protobuf byte fields

## Source

The [reference](../../lean/Reference/PBBytes.lean) applies the [pinned EthLib encoder](../../verification/pb-varint/lean/Imports/EthLib/Networking/Encoding/Protobuf.lean) to one length-delimited record. The [correspondence proof](../../lean/Proofs/PBBytesReference.lean) splits the result into the key, length and unchanged payload. Each integer has at most ten base-128 digits. The top three field bits drop out in the u64 key calculation.

## Assumptions

The [caller contract](../reference/peer-ids.md#function-libp2p_pb_bytes) specifies the buffers, size and ownership rules. The ISA boundaries also require the exact executable bytes, valid return state, baseline ISA features and ordinary memory with the specified permissions. The RISC-V boundary requires the stated address translations, physical separation and ordinary RAM behavior. The proofs assume exclusive access to the output slices and stable inputs for the duration of the call. Execution uses public addresses, field number and length. Timing assumes fixed cost for the classified instructions and excludes microarchitectural effects such as speculation.

## Execution and binding

The two loops emit unsigned varints before a byte loop copies the payload. The machine proofs track the cursor, show that reads still see the original source and request, and derive the stored count from the final cursor. The public trace allows the payloads of two runs to differ.

The [linked check](../../verification/pb-bytes/check-linked.py) compares the full leaf image with the runner and direct test on each target. It checks the frame allocations and all 20 calling sequences in the signing, Identify and gossip functions, including each branch destination. Callers place the four request words, count and saved cursor in 48 bytes of private stack space. They pass aligned bases, encode the low address bits as offsets and add the returned length to the saved cursor. The check assumes the pinned extraction tools and a loader preserving the linked text. The callers retain their own proof obligations for available space and slice separation.

The [reference cases](../../verification/pb-bytes/ReferenceVectors.lean) and [direct vectors](../../verification/pb-bytes/vectors.c) cover empty slices, all offset pairs, key overflow and length transitions. The direct vectors also compare untouched bytes around the outputs and check input preservation.
