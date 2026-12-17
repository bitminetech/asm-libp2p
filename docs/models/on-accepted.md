# Inbound connection handling

## Reference and interface

The [reference](../../lean/Reference/OnAccepted.lean) combines the [pinned inbound connection rule](https://github.com/bitminetech/asm-libp2p/blob/da77e5c6fe2be89972718d6c07c21c19f702107c/docs/reference/connections.md#function-libp2p_on_accepted) with the repository's connection allocator, handle layout, action list and release rules. The [dispatcher](../reference/connections.md#function-libp2p_on_accepted) passes the state, event, actions and clock pointers explicitly. The handler reads the first 56 event bytes. Its two nested call sites use a zero transport flag, a time word and a connection offset in the private frame.

## Conditions and effects

The [requirements](../../lean/Requirements/OnAccepted.lean) assume a validated event, an aligned action list with offset 24, exclusive access to writable regions, and consistent table, allocation and rollback metadata. Each ISA boundary requires mapped code, a legal return, adequate stack and buffer permissions and the corresponding callee entry conditions. RISC-V uses ordinary RAM and the specified extension profile including integer multiplication. The caller is responsible for these conditions.

The result includes the allocator's memory effects, the four address words, the new phase with the low generation word preserved, and the selected action or cleanup. The action count changes after the complete record has been written. Failure to publish ADOPT invokes the verified release path. The effects include private stack writes. Each proof bounds execution by 4,950 instructions plus eleven per connection table entry, including nested calls.

The public trace depends on code, stack and buffer addresses, action-list size and count, slot layout and selection, transport, heap metadata and the release request on rollback. Token and address contents do not determine the trace. The timing claim assumes equal instruction costs for matching architectural observations. It excludes speculative execution, cache effects and interference. The caller must protect the input buffers and the action list.

## Checks

The [linked checker](../../verification/on-accepted/check-linked.py) checks the dispatcher's argument sequence and continuation, handler bytes, and calls to connection allocation, slot allocation, heap allocation, connection release and heap release. It checks the handler and all five callee images in both production and vector executables. The [assembly vectors](../../verification/on-accepted/vectors.c) and [Lean vectors](../../verification/on-accepted/ReferenceVectors.lean) cover 8,820 cases including slot exhaustion, allocator outcomes, generation rollover, prior actions and every remaining capacity from zero through 48 bytes.

The trusted base includes the Lean kernel, pinned ISA models and decoders, binary extraction tools, loader preservation of the checked images, and the vector harness.
