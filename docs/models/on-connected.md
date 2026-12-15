# Starting a TCP connection upgrade

## Source

- The [connection contract](../reference/connections.md#function-libp2p_on_connected) defines the dialing transition. The [reference](../../lean/Reference/OnConnected.lean) compares the packed generation and phase, then uses EthLib unsigned varints for the two multistream frames.
- The [ARM64](../../lean/Models/OnConnectedARM64.lean), [x86-64](../../lean/Models/OnConnectedX86_64.lean) and [RISC-V](../../lean/Models/OnConnectedRISCV64.lean) models execute the handler through its return and record instruction fetches and data accesses.
- The [linked checker](../../verification/on-connected/check-linked.py) compares runner and vector executable bytes, resolves the literal, checks the dispatcher frame and CONNECTED arm, and checks the return path. The dispatcher ignores the internal status. A newly allocated dialing connection starts with an empty queue.
- The vectors cover every valid queue occupancy, both slots, two out-of-range indices, a stale generation, a phase mismatch, QUIC, previously set flags and high bits. The direct harness compares the entire state, guard words and event.

## Assumptions

- The caller establishes the [entry requirements](../reference/connections.md#function-libp2p_on_connected), including exclusive access to ordinary memory, the initialized table and the event extent. The linked dispatcher supplies the read-only literal. The proof accepts arbitrary handle bits.
- The loader and caller provide stable executable code, an aligned core stack and an external return address. RV64 assumes multiplication support, user translation and physical separation of writable and protected bytes.
- Public data include the code and argument addresses, stack position, handle, table geometry, selected phase, generation, flags and queue length. Other bytes including queued data and keys may vary independently.
- Timing assumes operand-independent latency for the modeled instructions at fixed addresses. Physical side channels are outside the model.
- Trust includes the pinned ISA models, scoped x86 decoder, Lean kernel, toolchain, linked binary readers and vector harness.
