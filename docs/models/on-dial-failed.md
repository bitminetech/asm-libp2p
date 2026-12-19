# Handling a TCP DIAL_FAILED event

## Reference and inputs

The [pinned requirements](https://github.com/bitminetech/asm-libp2p/blob/5ba2c944587dc951510fe937d7732a431ba61676/docs/reference/connections.md#function-libp2p_on_dial_failed) specify lookup, conditional teardown and release. The [reference](../../lean/Reference/OnDialFailed.lean) uses the [connection table](../../lean/Reference/Conn.lean) to select the connection. The dispatcher passes the address of the handle at byte 16 of the DIAL_FAILED event. Separate buffers supply the node state, action list and current time.

The [input relation](../../lean/Requirements/OnDialFailed.lean) requires nonoverlapping aligned buffers, a valid table layout and, on a hit, a matching phase and slot. A handle can be stale. When teardown is required the caller supplies the current time, reason 1, a consistent stream chain, peer metadata and allocator state. The release request describes the heap and live count after that optional operation. Each callee must be callable at its linked address with the actual input words, permissions, saved return address and private stack. The [nested conditions](../../lean/Models/OnDialFailedARM64Nested.lean) require each callee's writable footprint to lie inside the permitted state, actions or nested stack.

## Execution and bounds

A lookup miss or a QUIC slot returns zero immediately. A TCP hit in phase 7 proceeds directly to release. A TCP hit in phase 1 runs [connection teardown](conn-teardown.md) before [slot release](conn-free.md). All other phases leave the buffers untouched. A full output list may suppress notifications. The [execution relation](../../lean/Requirements/OnDialFailedARM64Execution.lean) joins actual machine states at each call and return. It records one lookup, at most one teardown and at most one release. The local limits are 33 instructions on x86-64 and RISC-V and 34 on ARM64. Add at most 37 instructions for lookup, the teardown bounds including its transitive calls when applicable, and at most 946 instructions for release. The three callees reuse the same private 3,072-byte stack region below the local frame.

## Disclosure and external effects

The caller controls invocation timing and grants exclusive access. The reference request, lookup metadata, phase, connection and stream layout, capacity, time, allocation choices, nested requests, code and buffer addresses and sizes are public. Other memory, including initial stack contents, may vary. The [paired traces](../../lean/Requirements/OnDialFailedARM64Pairs.lean) cover the selected path and the callee traces. Timing assumes fixed operand latency for the approved instructions. Speculation and physical side channels are outside this model. Only status zero and the specified state and action updates are outputs. Keep all scratch storage private. No OS I/O occurs.

The [reference vectors](../../verification/on-dial-failed/ReferenceVectors.lean) and [executable cases](../../verification/on-dial-failed/vectors.c) each exercise 5,280 combinations. They include out-of-range, generation and phase failures, QUIC slots, late failures on open slots, already closing connections, full action lists, nested stream cleanup and peer handoff. The [linked-code checks](../../verification/on-dial-failed/check-linked.py) cover the dispatcher, local body and transitive call edges on every target.
