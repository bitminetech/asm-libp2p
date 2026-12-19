# Validating an event before dispatch

## Reference and input layout

The [pinned event requirements](https://github.com/bitminetech/asm-libp2p/blob/be884453149311dd9d75238a8986be1bbdb90ce2/docs/reference/node.md#type-event) specify the records passed to the node. The [reference](../../lean/Reference/CheckEventValidation.lean) uses natural numbers for offsets, lengths and padding. The assembly checks the remaining space before advancing over a part. For publication and partial sends, this avoids accepting a wrapped sum of lengths. The [arithmetic proofs](../../lean/Proofs/CheckEventArithmetic.lean) relate those checks to the reference.

The outer event list supplies the readable extent. The validator checks that the header fits before reading it and requires the event size to fit before reading kind-specific fields. A stream proposal occupies 136 bytes including its length word. A record has at most four proposals, each containing one to 128 bytes with no newline. The node supplies the RPC and data limits at byte offsets 688 and 696 and the partial-message and QUIC switches at offsets 1216 and 1520.

## Entry and memory

The [input relation](../../lean/Requirements/CheckEvent.lean) relates public fields to little-endian memory as they are reached. Truncated inputs need no inaccessible bytes. Read-only inputs may overlap. The caller provides stable permissions and bytes throughout the call and exclusive use of a 16-byte private stack area below the incoming stack pointer. On x86-64 the incoming return address occupies another eight bytes. No other memory changes on either return path. There are no callbacks, pending accesses, resource transfers or external effects.

The [ARM64](../../lean/Models/CheckEventARM64Entry.lean), [x86-64](../../lean/Models/CheckEventX86_64Entry.lean) and [RISC-V](../../lean/Models/CheckEventRISCV64Entry.lean) entry conditions specify the loaded images, registers, permissions and return sites. RISC-V requires flat mapped ordinary RAM, the stated Sail fetch and data profile, and an executable continuation after the nested call. The address path establishes the entry conditions for [CheckAddr](../reference/node.md#function-libp2p_check_addr) on the 32 bytes at offset 24. The [linked image check](../../verification/check-event/check-linked.py) verifies the step entry edge and the address call.

## Bounds and public observations

The [dispatch proof](../../lean/Proofs/CheckEventDispatch.lean) bounds the execution by 1,129 blocks of at most eight instructions. Setup, final branches, the address call and restoration add at most 17 instructions. This gives an upper bound of 9,049 modeled instructions.

Placement, input pointers, extent, the inspected event fields including proposal names, and configuration values used for validation are public. All other payload bytes, node secrets and prior private stack contents may vary. Callers must keep secrets out of the public fields, protect temporary stack contents and control their own preparation, scheduling and use of the disclosed status. Each public path fixes instruction fetches, data addresses and nested calls. Timing assumes operand-independent latency for the listed integer operations and the callee timing model. The claim excludes speculative and physical side channels.

The [Lean](../../verification/check-event/ReferenceVectors.lean) and [executable](../../verification/check-event/vectors.c) tests each cover 549 cases.
