# Outbound stream creation

## Source

The [pinned stream contract](https://github.com/bitminetech/asm-libp2p/blob/041d83aa0ce52da9563e854464873867f59aeae3/docs/reference/streams.md#function-libp2p_stream_open) defines ID reservation, ownership and release. The [Lean reference](../../lean/Reference/StreamOpen.lean) implements those rules using the [slot allocator](stream-new.md), [header sender](stream-ms-out.md), [proposal sender](stream-propose.md), [stream release](stream-free.md) and [heap release](heap-free.md). The senders supply the framing rules for [multistream-select](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/connections/README.md#multistream-select).

The [interface](../reference/streams.md#function-libp2p_stream_open) has [ARM64](../../lean/Models/StreamOpenARM64Contract.lean), [x86-64](../../lean/Models/StreamOpenX86_64Contract.lean) and [RISC-V](../../lean/Models/StreamOpenRISCV64Contract.lean) contracts.

## Assumptions

The caller supplies a live connection and consistent slot, heap and queue snapshots. The [validity conditions](../../lean/Requirements/StreamOpen.lean) tie the snapshots to the branch that uses them. Each selected callee must have legal inputs, address permissions and private storage at its call boundary. The proofs establish the actual control transfer, link, arguments and memory at that boundary. After each return they use the callee theorem to recover the state, preserve saved pointers and constrain writes. The cleanup path reads the successor from state and checks it against the release contract.

The state, request, output and stack are exclusive for the call. No callback or outstanding I/O may access them. The loader supplies the executable image, the constant multistream header, the five callees at their specified displacements and an external return address. The RISC-V model requires ordinary RAM, distinct physical storage for protected bytes and writes, and the declared instruction profile including multiplication.

The private stack bound including nested calls is 1,232 bytes on ARM64 and RISC-V and 1,264 bytes on x86-64 including the incoming link. Execution charges the actual length of each local segment plus the budgets of the selected child calls. Allocation costs at most 1,350 instructions plus 11 per eligible row. Header queueing costs at most 2,700 plus six per framed byte and six per input byte (seven per input byte on RISC-V). Proposal queueing costs at most 4,600 on ARM64 and x86-64 or 4,700 on RISC-V. Stream release costs at most 2,000 plus 942 per queued node. Direct heap release costs at most 922 on ARM64 or 930 on x86-64 and RISC-V.

The public trace fixes the buffer addresses, stack, connection and stream metadata, lengths, heap layout and allocation decisions. The proofs compare runs with different proposal bytes of equal length. The caller controls disclosure of the output, state and stale stack contents. The instruction timing model excludes physical side channels.

The [linked check](../../verification/stream-open/check-linked.py) compares the implementation, callee images and header in the production and vector binaries and checks both production callers. The [reference vectors](../../verification/stream-open/ReferenceVectors.lean) and [direct vectors](../../verification/stream-open/vectors.c) cover 2,880 cases each, including counter wrap, slot exhaustion, both queue failures and successful opens.
