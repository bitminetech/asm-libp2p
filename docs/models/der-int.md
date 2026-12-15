# DER integer encoding

## Source

The [requirements](../reference/peer-ids.md#function-libp2p_der_int) specify the wire format and buffer ownership. The [reference](../../lean/Reference/DerInt.lean) uses two complete [pinned EthLib modules](../../verification/der-int/lean/Imports/ethlib.lock.json).

The local assembly and proof development adapt [asm-quic's integer encoder](https://github.com/bitminetech/asm-quic/tree/4867d11d8dc5204e140325bfa05747e41cba87b1) under the shared MIT license. The local [baseline obligations](../../lean/Requirements/DerIntBaseline.lean) use the libp2p ISA pins and platform model. The proof covers [ARM64](../../lean/Models/DerIntARM64.lean), [x86-64](../../lean/Models/DerIntX86_64.lean) and [RV64](../../lean/Models/DerIntRISCV64.lean) directly. The [artifact checker](../../verification/der-int/check-linked.py) binds both call sites and the complete vector entry to the local image.

## Assumptions

- The loader preserves executable bytes, permissions and direct relative calls under the [load mapping](../../lean/Models/DerIntContract.lean). Each target supplies a valid core ABI entry, stack and return address.
- The caller establishes input stability and exclusive ownership of the written regions. Concurrent activity must preserve the code, return path, accessible regions and address translation throughout the invocation. Disjoint callers can share read-only input. The leaf has no synchronization or pending operations.
- RV64 uses compressed instructions, stable ordinary RAM in user mode and the stated Sail control registers. The last fetch includes the two linked alignment bytes following the 82-byte body. Writable addresses have no physical aliases.
- The trace exposes public addresses and the number of discarded zeros and sign octets. Timing charges depend only on the modeled access trace. The CPU must implement the selected integer instructions without additional operand-dependent timing.
- Trust includes the pinned ISA semantics, Lean kernel, LLVM disassembly and symbol tools, link maps, image extraction and comparison. The caller establishes argument validity and controls publication of the written prefix.
