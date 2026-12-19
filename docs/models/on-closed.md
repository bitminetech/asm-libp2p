# Handling a TCP CLOSED event

## Reference and inputs

The [pinned requirements](https://github.com/bitminetech/asm-libp2p/blob/e8b2d1f6ba2f89a99e0548c9dd9ba28eb9ad8928/docs/reference/connections.md#function-libp2p_on_closed) specify lookup, conditional teardown and release. The [reference](../../lean/Reference/OnClosed.lean) uses the [connection table](../../lean/Reference/Conn.lean) to select the connection. The dispatcher passes the address of the handle at byte 16 of the CLOSED event. Separate buffers supply the node state, action list and current time.

The [input relation](../../lean/Requirements/OnClosed.lean) requires nonoverlapping aligned buffers, a valid table layout and, on a hit, a matching phase and slot. A handle can be stale. When teardown is required the caller supplies the current time, reason 7, a consistent stream chain, peer metadata and allocator state. The release request describes the heap and live count after that optional operation. Each callee must be callable at its linked address with the actual input words, permissions, saved return address and private stack. The [nested conditions](../../lean/Models/OnClosedARM64Nested.lean) require each callee's writable footprint to lie inside the permitted state, actions or nested stack.

## Execution and bounds

A lookup miss or a QUIC slot returns zero immediately. A TCP hit in phase 7 proceeds directly to release. All other TCP hits run [connection teardown](conn-teardown.md) before [slot release](conn-free.md). A full output list may suppress notifications. The [execution relation](../../lean/Requirements/OnClosedARM64Execution.lean) joins actual machine states at each call and return. It records one lookup, at most one teardown and at most one release. The local limits are 31 instructions on x86-64 and RISC-V and 32 on ARM64. Add at most 37 instructions for lookup, the teardown bounds including its transitive calls when applicable, and at most 946 instructions for release. The three callees reuse the same private 3,072-byte stack region below the local frame.

## Disclosure and external effects

The caller controls invocation timing and grants exclusive access. The reference request, lookup metadata, phase, connection and stream layout, capacity, time, allocation choices, nested requests, code and buffer addresses and sizes are public. Other memory, including initial stack contents, may vary. The [paired traces](../../lean/Requirements/OnClosedARM64Pairs.lean) cover the selected path and the callee traces. Timing assumes fixed operand latency for the approved instructions. Speculation and physical side channels are outside this model. Only status zero and the specified state and action updates are outputs. Keep all scratch storage private. No OS I/O occurs.

The [reference vectors](../../verification/on-closed/ReferenceVectors.lean) and [executable cases](../../verification/on-closed/vectors.c) each exercise 5,120 combinations. They include out-of-range, generation and phase failures, QUIC slots, already closing connections, full action lists, nested stream cleanup and peer handoff. The [linked-code checks](../../verification/on-closed/check-linked.py) cover the dispatcher, local body and transitive call edges on every target.
