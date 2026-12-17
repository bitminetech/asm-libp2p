# Outbound dial handling

## Reference and interface

The [reference](../../lean/Reference/OnDial.lean) combines the [pinned outbound connection rule](https://github.com/bitminetech/asm-libp2p/blob/4d8860c11b1044e356cdb4a0c0949657b861ef68/docs/reference/connections.md#function-libp2p_on_dial) with the repository's connection allocator, handle layout, action list and release rules. The [dispatcher](../reference/connections.md#function-libp2p_on_dial) passes the state, event, actions and clock pointers explicitly. The handler uses a 128-byte event prefix. It supplies the outbound and transport flags and a time word to the allocator, and the allocated offset to the release routine on rollback.

## Conditions and effects

The [requirements](../../lean/Requirements/OnDial.lean) assume a validated event, an aligned action list with offset 24, exclusive access to writable regions, and consistent table, allocation and rollback metadata. Each ISA boundary requires mapped code, a legal return, adequate stack and buffer permissions and the corresponding callee entry conditions. RISC-V uses ordinary RAM and the specified extension profile including integer multiplication. The caller is responsible for these conditions.

The result includes allocation effects and private stack writes. A new slot receives the tag, address, length and declared bytes of the expected peer ID. A QUIC dial records the socket for later processing. A TCP dial publishes a 56-byte action or releases the allocation if space runs out. Allocation failure can publish a 32-byte failure record. The count changes only after writing the entire record.

The instruction bounds include nested calls. ARM64 and x86-64 start at 4,960 instructions and add five and six instructions per peer ID byte respectively. RISC-V starts at 4,980 and adds seven per byte. All three add eleven per connection table entry.

The public trace depends on code, stack and buffer addresses, action-list size and count, slot layout and selection, transport, peer ID length, heap metadata and the release request on rollback. Tag, address and peer ID contents do not determine the trace. The timing claim assumes equal instruction costs for matching architectural observations. It excludes speculative execution, cache effects and interference. The caller must protect the input buffers and the action list.

## Checks

The [linked checker](../../verification/on-dial/check-linked.py) checks the dispatcher's argument sequence and continuation, handler bytes, and calls to connection allocation, slot allocation, heap allocation, connection release and heap release. It checks the handler and all five callee images in both production and vector executables. The [assembly vectors](../../verification/on-dial/vectors.c) and [Lean vectors](../../verification/on-dial/ReferenceVectors.lean) cover 23,400 cases including both transports, every legal peer ID length, slot exhaustion, allocator outcomes, generation rollover, prior actions and remaining capacities from zero through 64 bytes.

The trusted base includes the Lean kernel, pinned ISA models and decoders, binary extraction tools, loader preservation of the checked images, and the vector harness.
